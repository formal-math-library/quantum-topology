import Canon.GukovManolescu.PlumbedKnot
import Canon.Lemmas.Knot.LinkingDeterminant
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.MeridianPair
import Canon.Lemmas.Knot.SphereCarrier
import Canon.Lemmas.Knot.SphereFramingLinking
import Canon.Lemmas.Knot.SphereLinkingNumber
import Canon.Lemmas.Kirby.HopfLinking
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.TrefoilKnotted
import Canon.Lemmas.Surgery.UnknotSurgery
import Canon.Lemmas.Kirby.HopfComplement
import Canon.Lemmas.Kirby.HopfSlide
import Canon.Lemmas.Kirby.TrefoilSphere
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Kirby.UnknotTrace
import Canon.Lemmas.FundamentalGroup.Commute
import Canon.Lemmas.Knot.LinkFilling
import Canon.Lemmas.Knot.SphereBridge
import Canon.Lemmas.Knot.TubeAmbientSphere
import Canon.Lemmas.DehnSurgery.PairPresentation
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Knot.TubeFlip
import Canon.Lemmas.Manifold3.SurgeryLinkingHomology
import Canon.Lemmas.Manifold3.SurgeryMapDisc
import Canon.Lemmas.Manifold3.UnknotTwistSurgery
import Canon.Lemmas.GukovManolescu.PlumbedUnimodular
import Canon.Lemmas.GukovManolescu.PushedKnot
import Canon.Lemmas.GukovManolescu.SeifertFraming
import Canon.Lemmas.GukovManolescu.TorusPlumbing.Legs
import Canon.Lemmas.GukovManolescu.TorusPlumbing.Main
import Canon.Lemmas.FurtherNotions.PlumbingWRT.Presentation

/-!
# Tests for plumbing links and plumbed knots

The linking numbers of a plumbing link of a tree give the adjacency matrix of the tree back up to
sign; the Hopf link is the plumbing link of an edge, and links with vanishing linking number are
not.  Surgery on the Hopf link presents the plumbing of an edge, only with the orientations that
make the linking number `+1`.  The vertex of weight `-1` carries an unknot as plumbed knot; a
vertex of another weight than `±1` carries none, no single vertex carries a trefoil, and the
leaf at the centre of `-1; -2, -3` is the right-handed trefoil, and the end of a longer leg there
is a knot in the plumbing `-1; -2, -3, -7`.  The graph framing, the image of
the parallel of the distinguished component, is `p + 6` from the Seifert framing for the trefoil
and in general the surgery coefficient of the weight of the leaf; the knot does not depend on
that weight.  Every weighted tree presents a closed oriented 3-manifold, and its first homology is
the cokernel of the linking matrix.
-/

namespace Plumbing

open Metric Knot
open scoped Manifold ContDiff

/-- The unit sphere of `ℝ⁴`. -/
abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {n : ℕ}

/-! ### Linking numbers of links with two components -/

/-- Two links with two components and the same image have the same linking number up to sign. -/
theorem natAbs_sphereLinkingNumber_eq_of_carrier {P Q : Link (𝓡 3) S3 2}
    (h : P.carrier = Q.carrier) :
    (P.sphereLinkingNumber 0 1).natAbs = (Q.sphereLinkingNumber 0 1).natAbs := by
  obtain ⟨σ, ε, hiso⟩ := Link.unorientedEquivalent_of_carrier_eq_sphere P Q h
  rw [← hiso.sphereLinkingNumber_eq, Link.sphereLinkingNumber_reorient,
    Link.sphereLinkingNumber_reindex]
  have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have hs : P.sphereLinkingNumber (σ 0) (σ 1) = P.sphereLinkingNumber 0 1 := by
    generalize σ 0 = a, σ 1 = b at hne ⊢
    fin_cases a <;> fin_cases b
    · exact absurd rfl hne
    · rfl
    · exact Link.sphereLinkingNumber_symm P 1 0
    · exact absurd rfl hne
  rw [hs, Int.natAbs_mul, Int.natAbs_mul]
  cases ε 0 <;> cases ε 1 <;> simp

/-- The image of a link with two components is the union of its components. -/
theorem carrier_two (P : Link (𝓡 3) S3 2) : P.carrier = Set.range (P 0) ∪ Set.range (P 1) := by
  ext x
  simp [Link.carrier, Fin.exists_fin_two]

/-- The image of a knot is the range of its parametrisation. -/
theorem carrier_one (K : Link (𝓡 3) S3 1) : K.carrier = Set.range (K 0) := by
  ext x
  simp [Link.carrier]

/-- The meridian of a component links that component once. -/
theorem natAbs_sphereLinkingNumber_meridianPair {m : ℕ} {K : Link (𝓡 3) S3 m} (T : Tube K)
    (j : Fin m) : ((T.meridianPair j).sphereLinkingNumber 0 1).natAbs = 1 := by
  rcases lt_or_gt_of_ne (T.frameDet_ne_zero j (0, 0)) with h | h
  · rw [T.sphereLinkingNumber_meridianPair_of_frameDet_neg j h]; rfl
  · rw [T.sphereLinkingNumber_meridianPair_of_frameDet_pos j h]; rfl

/-- A component of a link together with a meridian of a component in a tube of the link. -/
noncomputable def withMeridian {m : ℕ} {K : Link (𝓡 3) S3 m} (T : Tube K) (a j : Fin m) :
    Link (𝓡 3) S3 2 where
  toFun i := if i = 0 then K a else T.meridian j 0
  contMDiff' i := by
    split
    · exact K.contMDiff a
    · exact (T.meridian j).contMDiff 0
  periodic' i := by
    split
    · exact K.periodic a
    · exact (T.meridian j).periodic 0
  mfderiv_ne_zero' i t := by
    fin_cases i
    · exact K.mfderiv_ne_zero a t
    · exact (T.meridian j).mfderiv_ne_zero 0 t
  injective' i i' s t h := by
    have key : ∀ s t, K a s ≠ T.meridian j 0 t := fun s t e => by
      change K a s = T j (0, Complex.exp (t * Complex.I)) at e
      rw [← T.core] at e
      exact Complex.exp_ne_zero _ (T.injective e).2.1.symm
    fin_cases i <;> fin_cases i'
    · exact ⟨rfl, (K.injective h).2⟩
    · exact absurd h (key s t)
    · exact absurd h.symm (key t s)
    · exact ⟨rfl, ((T.meridian j).injective h).2⟩

/-- The meridian of a component in a tube of a link does not link the other components. -/
theorem sphereLinkingNumber_withMeridian_of_ne {m : ℕ} {K : Link (𝓡 3) S3 m} (T : Tube K)
    {a j : Fin m} (h : a ≠ j) : (withMeridian T a j).sphereLinkingNumber 0 1 = 0 := by
  refine Link.sphereLinkingNumber_eq_zero_of_disc _ 0 1 (d := fun w => T j (0, w)) ?_ (fun t => rfl)
    fun w _ ⟨s, hs⟩ => ?_
  · exact (T.contMDiff j).comp (contMDiff_const.prodMk contMDiff_id)
  · change K a s = T j (0, w) at hs
    rw [← T.core] at hs
    exact h (T.injective hs).1

/-! ### Plumbing links of trees -/

/-- The linking numbers of a plumbing link of a tree are, up to sign, its adjacency matrix, the
part off the diagonal of the source's linking matrix. -/
theorem IsChainedLink.natAbs_sphereLinkingNumber {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {L : Link (𝓡 3) S3 n} (hL : IsChainedLink G L)
    {i k : Fin n} (hik : i ≠ k) :
    (L.sphereLinkingNumber i k).natAbs = if G.Adj i k then 1 else 0 := by
  obtain ⟨hG, L', σ, hiso, hstep⟩ := hL
  choose T j hadj hcar using fun b : {b : Fin n // b.val ≠ 0} => (hstep b.1).2 b.2
  let p : {b : Fin n // b.val ≠ 0} → Fin n := fun b => Fin.castLE b.1.isLt.le (j b)
  have hp : ∀ b, (p b).val < b.1.val := fun b => (j b).isLt
  have hkey : ∀ (a : Fin n) (b : {b : Fin n // b.val ≠ 0}), a.val < b.1.val →
      (L'.sphereLinkingNumber (σ a) (σ b.1)).natAbs = if a = p b then 1 else 0 := by
    intro a b hab
    let f : Fin 2 ↪ Fin n := ⟨![σ a, σ b.1], by
      intro x y hxy
      have hne : σ a ≠ σ b.1 := σ.injective.ne (Fin.ne_of_val_ne hab.ne)
      fin_cases x <;> fin_cases y <;> simp_all⟩
    have e : L'.sphereLinkingNumber (σ a) (σ b.1) = (L'.sublink f).sphereLinkingNumber 0 1 :=
      (L'.sphereLinkingNumber_sublink f 0 1).symm
    have ha : σ (Fin.castLE b.1.isLt.le (⟨a.val, hab⟩ : Fin b.1.val)) = σ a := rfl
    have hc1 : Set.range (L' (σ b.1)) = Set.range ((T b).meridian (j b) 0) := by
      have h := hcar b
      rwa [carrier_one, carrier_one] at h
    rw [e]
    by_cases h : a = p b
    · rw [if_pos h, natAbs_sphereLinkingNumber_eq_of_carrier (Q := (T b).meridianPair (j b)),
        natAbs_sphereLinkingNumber_meridianPair]
      rw [carrier_two, carrier_two]
      subst h
      exact congrArg₂ (· ∪ ·) rfl hc1
    · rw [if_neg h, natAbs_sphereLinkingNumber_eq_of_carrier
        (Q := withMeridian (T b) ⟨a.val, hab⟩ (j b))]
      · have hne : (⟨a.val, hab⟩ : Fin b.1.val) ≠ j b := fun e' => h (Fin.ext
          (congrArg Fin.val e' :))
        rw [sphereLinkingNumber_withMeridian_of_ne (T b) hne, Int.natAbs_zero]
      · rw [carrier_two, carrier_two]
        exact congrArg₂ (· ∪ ·) rfl hc1
  let f : {b : Fin n // b.val ≠ 0} → G.edgeSet := fun b => ⟨s(σ (p b), σ b.1), hadj b⟩
  have hfinj : Function.Injective f := by
    intro b b' h
    rcases Sym2.eq_iff.1 (Subtype.ext_iff.1 h) with ⟨-, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext (σ.injective h2)
    · have h1' := congrArg Fin.val (σ.injective h1)
      have h2' := congrArg Fin.val (σ.injective h2)
      have := hp b
      have := hp b'
      omega
  have hfsurj : Function.Surjective f := by
    refine ((Fintype.bijective_iff_injective_and_card f).2 ⟨hfinj, ?_⟩).2
    have h1 : G.edgeFinset.card + 1 = Fintype.card (Fin n) := hG.card_edgeFinset
    have hn : 0 < n := Fin.pos i
    have h2 : Fintype.card {b : Fin n // b.val ≠ 0} = n - 1 := by
      have : (fun b : Fin n => b.val ≠ 0) = fun b => ¬b = ⟨0, hn⟩ :=
        funext fun b => by simp [Fin.ext_iff]
      simp only [ne_eq, Fin.ext_iff] at this
      rw [Fintype.card_subtype, Finset.filter_congr (q := fun b => b ≠ (⟨0, hn⟩ : Fin n))
        fun b _ => by simp [Fin.ext_iff], Finset.filter_ne', Finset.card_erase_of_mem
        (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rw [h2, ← SimpleGraph.edgeFinset_card, ← Nat.add_right_cancel_iff (n := 1), h1,
      Fintype.card_fin]
    omega
  have hadj_iff : ∀ (a : Fin n) (b : {b : Fin n // b.val ≠ 0}), a.val < b.1.val →
      (G.Adj (σ a) (σ b.1) ↔ a = p b) := by
    intro a b hab
    refine ⟨fun h => ?_, fun h => h ▸ hadj b⟩
    obtain ⟨b', hb'⟩ := hfsurj ⟨s(σ a, σ b.1), h⟩
    rcases Sym2.eq_iff.1 (Subtype.ext_iff.1 hb') with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain rfl : b' = b := Subtype.ext (σ.injective h2)
      exact (σ.injective h1).symm
    · have h1' := congrArg Fin.val (σ.injective h1)
      have h2' := congrArg Fin.val (σ.injective h2)
      have := hp b'
      omega
  rw [hiso.sphereLinkingNumber_eq]
  obtain ⟨a, rfl⟩ := σ.surjective i
  obtain ⟨b, rfl⟩ := σ.surjective k
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_iff.2 fun e => hik (congrArg σ e)) with h | h
  · rw [hkey a ⟨b, by omega⟩ h]
    exact if_congr (hadj_iff a ⟨b, by omega⟩ h).symm rfl rfl
  · rw [Link.sphereLinkingNumber_symm, hkey b ⟨a, by omega⟩ h]
    exact if_congr ((hadj_iff b ⟨a, by omega⟩ h).symm.trans (SimpleGraph.adj_comm _ _ _)) rfl rfl

/-- A plumbing link with one component is an unknot, and every unknot is one. -/
theorem isChainedLink_fin_one_iff (G : SimpleGraph (Fin 1)) (L : Link (𝓡 3) S3 1) :
    IsChainedLink G L ↔ L.IsotopicB unknot.toSphere := by
  constructor
  · rintro ⟨-, L', σ, hiso, h⟩
    refine hiso.trans ((Link.IsotopicB.of_eq ?_).trans ((h 0).1 rfl))
    refine Link.ext fun i t => ?_
    rw [Subsingleton.elim i (σ 0)]
    rfl
  · intro h
    refine ⟨SimpleGraph.IsTree.of_subsingleton, L, 1, Link.IsotopicB.refl L,
      fun i => ⟨fun _ => ?_, fun hi => absurd (by omega) hi⟩⟩
    refine (Link.IsotopicB.of_eq ?_).trans h
    refine Link.ext fun k t => ?_
    rw [Subsingleton.elim k i]
    rfl

/-- The trefoil is not the plumbing link of a point. -/
theorem not_isChainedLink_leftTrefoil (G : SimpleGraph (Fin 1)) :
    ¬ IsChainedLink G leftTrefoil.toSphere := fun h =>
  not_isotopic_leftTrefoil_unknot <| Link.isotopic_of_isotopic_toSphere_both
    (Link.IsotopicB.refl _) ((isChainedLink_fin_one_iff G _).1 h)

/-- A graph on two vertices with an edge is a tree. -/
theorem isTree_of_adj {G : SimpleGraph (Fin 2)} (h : G.Adj 0 1) : G.IsTree := by
  have e : G = SimpleGraph.starGraph 0 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [SimpleGraph.starGraph, h, h.symm]
  exact e ▸ SimpleGraph.isTree_starGraph 0

open Knot.SphereTube in
/-- The great circle and the meridian of any of its tubes, in either order of the labels, form
the plumbing link of an edge. -/
theorem isChainedLink_of_isotopic_meridianPair {G : SimpleGraph (Fin 2)} (hG : G.Adj 0 1)
    (A : Tube greatCircle) (σ : Equiv.Perm (Fin 2)) {L : Link (𝓡 3) S3 2}
    (h : L.IsotopicB ((A.meridianPair 0).reindex σ.symm)) : IsChainedLink G L := by
  refine ⟨isTree_of_adj hG, (A.meridianPair 0).reindex σ.symm, σ, h, fun i => ⟨fun hi => ?_,
      fun hi => ?_⟩⟩
  · obtain rfl : i = 0 := Fin.ext hi
    refine Link.IsotopicB.of_eq ?_
    rw [← Surgery.Unknot.greatCircle_eq_unknot_toSphere]
    refine Link.ext fun k t => ?_
    rw [Subsingleton.elim k 0]
    change (A.meridianPair 0) (σ.symm (σ 0)) t = _
    rw [Equiv.symm_apply_apply]
    rfl
  · obtain rfl : i = 1 := Fin.ext (by omega)
    have he : greatCircle = ((A.meridianPair 0).reindex σ.symm).sublink
        ((Fin.castLEEmb (1 : Fin 2).isLt.le).trans σ.toEmbedding) := by
      refine Link.ext fun k t => ?_
      rw [Subsingleton.elim k 0]
      change _ = (A.meridianPair 0) (σ.symm (σ 0)) t
      rw [Equiv.symm_apply_apply]
      rfl
    refine ⟨he ▸ A, ⟨0, Nat.one_pos⟩, ?_, ?_⟩
    · revert hG
      obtain h0 | h0 : σ 0 = 0 ∨ σ 0 = 1 := by omega
      · have h1 : σ 1 = 1 := by have := σ.injective.ne (show (1 : Fin 2) ≠ 0 by decide); omega
        intro hG; show G.Adj (σ 0) (σ 1); rwa [h0, h1]
      · have h1 : σ 1 = 0 := by have := σ.injective.ne (show (1 : Fin 2) ≠ 0 by decide); omega
        intro hG; show G.Adj (σ 0) (σ 1); rw [h0, h1]; exact hG.symm
    · have hm : ∀ {K : Link (𝓡 3) S3 1} (e : greatCircle = K),
          ((e ▸ A : Tube K)).meridian 0 = A.meridian 0 := by
        rintro K rfl; rfl
      refine Eq.trans ?_ (congrArg Link.carrier (hm he)).symm
      rw [carrier_one, carrier_one]
      change Set.range ((A.meridianPair 0) (σ.symm (σ 1))) = _
      rw [Equiv.symm_apply_apply]
      rfl

open Knot.SphereTube in
/-- The complex Hopf link, with its labels in either order, is the plumbing link of an edge. -/
theorem isChainedLink_of_isotopic_complexHopf {G : SimpleGraph (Fin 2)} (hG : G.Adj 0 1)
    (σ : Equiv.Perm (Fin 2)) {L : Link (𝓡 3) S3 2}
    (h : L.IsotopicB (Kirby.complexHopf.reindex σ.symm)) : IsChainedLink G L :=
  isChainedLink_of_isotopic_meridianPair hG (tube 0) σ
    (h.trans ((isotopic_meridianPair_complexHopf 0).symm.reindex _))

/-- The complex Hopf link is the plumbing link of an edge. -/
theorem isChainedLink_complexHopf :
    IsChainedLink (SimpleGraph.starGraph (0 : Fin 2)) Kirby.complexHopf :=
  isChainedLink_of_isotopic_complexHopf (by simp [SimpleGraph.starGraph]) 1
    (Link.IsotopicB.of_eq rfl)

/-- The unlink of two circles is not the plumbing link of an edge. -/
theorem not_isChainedLink_unlink_two :
    ¬ IsChainedLink (SimpleGraph.starGraph (0 : Fin 2)) (unlink 2).toSphere := by
  classical
  intro h
  have := h.natAbs_sphereLinkingNumber (i := 0) (k := 1) (by decide)
  simp [Link.linkingNumber_unlink, SimpleGraph.starGraph] at this

/-- Two vertices without an edge have no plumbing link: a later component needs an earlier
neighbour. -/
theorem not_isChainedLink_bot (L : Link (𝓡 3) S3 2) :
    ¬ IsChainedLink (⊥ : SimpleGraph (Fin 2)) L := by
  rintro ⟨-, L', σ, -, h⟩
  obtain ⟨_, _, hadj, -⟩ := (h 1).2 one_ne_zero
  simp at hadj

/-! ### Chains and uniqueness of the tree -/

/-- A link with a tube, and one more component: the meridian of the component `j` in this tube. -/
noncomputable def addMeridian {m : ℕ} {K : Link (𝓡 3) S3 m} (T : Tube K) (j : Fin m) :
    Link (𝓡 3) S3 (m + 1) where
  toFun := Fin.snoc K.toFun ((T.meridian j) 0)
  contMDiff' i := by
    induction i using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact (T.meridian j).contMDiff 0
    | cast i => simp only [Fin.snoc_castSucc]; exact K.contMDiff i
  periodic' i := by
    induction i using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact (T.meridian j).periodic 0
    | cast i => simp only [Fin.snoc_castSucc]; exact K.periodic i
  mfderiv_ne_zero' i t := by
    have key : ∀ f g : ℝ → S3, f = g → mfderiv 𝓘(ℝ, ℝ) (𝓡 3) g t ≠ 0 →
        mfderiv 𝓘(ℝ, ℝ) (𝓡 3) f t ≠ 0 := by
      rintro f g rfl h
      exact h
    induction i using Fin.lastCases with
    | last => exact key _ _ (Fin.snoc_last ..) ((T.meridian j).mfderiv_ne_zero 0 t)
    | cast i => exact key _ _ (Fin.snoc_castSucc ..) (K.mfderiv_ne_zero i t)
  injective' i i' u v h := by
    have key : ∀ a u v, K a u ≠ T.meridian j 0 v := fun a u v e => by
      change K a u = T j (0, Complex.exp (v * Complex.I)) at e
      rw [← T.core] at e
      exact Complex.exp_ne_zero _ (T.injective e).2.1.symm
    induction i using Fin.lastCases with
    | last =>
      induction i' using Fin.lastCases with
      | last => simp only [Fin.snoc_last] at h; exact ⟨rfl, ((T.meridian j).injective h).2⟩
      | cast i' =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
        exact absurd h.symm (key i' v u)
    | cast i =>
      induction i' using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
        exact absurd h (key i u v)
      | cast i' =>
        simp only [Fin.snoc_castSucc] at h
        exact ⟨congrArg _ (K.injective h).1, (K.injective h).2⟩

open Knot.SphereTube in
/-- A chain of three unknots is the plumbing link of a path with three vertices. -/
theorem exists_isChainedLink_chain_three :
    ∃ L : Link (𝓡 3) S3 3, IsChainedLink (SimpleGraph.starGraph (1 : Fin 3)) L := by
  obtain ⟨χ, -, -, hχ⟩ := (isotopic_meridianPair_complexHopf 0).exists_diffeomorph_family_sphere
  have hP : Kirby.complexHopf.mapDiffeo (χ 1).symm = (tube 0).meridianPair 0 :=
    Link.ext fun i t => by
      rw [Link.mapDiffeo_apply, ← hχ i t, Diffeomorph.symm_apply_apply]
  let TP : Tube ((tube 0).meridianPair 0) := hP ▸ (Kirby.hopfTube 0).mapDiffeo (χ 1).symm
  refine ⟨addMeridian TP 1, SimpleGraph.isTree_starGraph 1, addMeridian TP 1, 1,
    Link.IsotopicB.refl _, fun i => ?_⟩
  fin_cases i
  · refine ⟨fun _ => Link.IsotopicB.of_eq ?_, fun h => absurd rfl h⟩
    rw [← Surgery.Unknot.greatCircle_eq_unknot_toSphere]
    exact Link.ext fun k t => by rw [Subsingleton.elim k 0]; rfl
  · refine ⟨fun h => absurd h Nat.one_ne_zero, fun _ => ?_⟩
    have he : greatCircle = (addMeridian TP 1).sublink
        ((Fin.castLEEmb (1 : Fin 3).isLt.le).trans (1 : Equiv.Perm (Fin 3)).toEmbedding) :=
      Link.ext fun k t => by rw [Subsingleton.elim k 0]; rfl
    refine ⟨he ▸ tube 0, ⟨0, Nat.one_pos⟩, ?_, ?_⟩
    · show (SimpleGraph.starGraph (1 : Fin 3)).Adj (0 : Fin 3) 1
      simp [SimpleGraph.starGraph]
    · have hm : ∀ {K : Link (𝓡 3) S3 1} (e : greatCircle = K),
          ((e ▸ tube 0 : Tube K)).meridian 0 = (tube 0).meridian 0 := by
        rintro K rfl; rfl
      refine Eq.trans ?_ (congrArg Link.carrier (hm he)).symm
      rw [carrier_one, carrier_one]
      rfl
  · refine ⟨fun h => absurd h two_ne_zero, fun _ => ?_⟩
    have he : (tube 0).meridianPair 0 = (addMeridian TP 1).sublink
        ((Fin.castLEEmb (2 : Fin 3).isLt.le).trans (1 : Equiv.Perm (Fin 3)).toEmbedding) := by
      refine Link.ext fun k t => ?_
      revert k
      exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
    refine ⟨he ▸ TP, ⟨1, Nat.one_lt_two⟩, ?_, ?_⟩
    · show (SimpleGraph.starGraph (1 : Fin 3)).Adj (1 : Fin 3) 2
      simp [SimpleGraph.starGraph]
    · have hm : ∀ {K : Link (𝓡 3) S3 2} (e : (tube 0).meridianPair 0 = K),
          ((e ▸ TP : Tube K)).meridian 1 = TP.meridian 1 := by
        rintro K rfl; rfl
      refine Eq.trans ?_ (congrArg Link.carrier (hm he)).symm
      rw [carrier_one, carrier_one]
      rfl

/-- A plumbing link determines its tree. -/
theorem IsChainedLink.eq_of_isChainedLink {G G' : SimpleGraph (Fin n)} {L : Link (𝓡 3) S3 n}
    (h : IsChainedLink G L) (h' : IsChainedLink G' L) : G = G' := by
  classical
  ext a b
  rcases eq_or_ne a b with rfl | hab
  · simp
  · have e := (h.natAbs_sphereLinkingNumber hab).symm.trans (h'.natAbs_sphereLinkingNumber hab)
    by_cases h1 : G.Adj a b <;> by_cases h2 : G'.Adj a b <;> simp_all

/-- A triangle has no plumbing link: the graph of a plumbing is a tree. -/
theorem not_isChainedLink_triangle (L : Link (𝓡 3) S3 3) :
    ¬ IsChainedLink (⊤ : SimpleGraph (Fin 3)) L := fun h => by
  have := h.1.card_edgeFinset
  simp at this
  revert this
  decide

/-! ### Plumbed knots -/

/-- The edge with the weights `a` and `b`. -/
def edgeGraph (a b : ℤ) : Graph 2 where
  graph := SimpleGraph.starGraph 0
  weight := ![a, b]

/-- A knot framed by `m` has the linking matrix of the edge without its first vertex. -/
theorem linkingMatrix_edgeGraph_succAbove (p m : ℤ) (L : Link (𝓡 3) S3 1) :
    L.linkingMatrix ((edgeGraph p m).deleteVertex 0).weight =
      ((edgeGraph p m).deleteVertex 0).linkingMatrix := by
  ext i j
  obtain rfl : i = 0 := Subsingleton.elim i 0
  obtain rfl : j = 0 := Subsingleton.elim j 0
  simp [Link.linkingMatrix, Graph.linkingMatrix, Graph.deleteVertex, edgeGraph]

open Knot.SphereTube Kirby in
/-- Both tori of the tube of the Hopf link preserve orientation. -/
theorem preservesOrientation_hopfTube (k : ℤ) :
    (hopfTube k).PreservesOrientation (Manifold.sphereOrientation 3) := by
  have hD : ∀ R : ℝ, ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞
      (fun x : ℝ × ℂ => (x.1, OpenPartialHomeomorph.univBall (0 : ℂ) R x.2)) := fun R =>
    (contDiff_fst.prodMk
      (OpenPartialHomeomorph.contDiff_univBall.comp contDiff_snd)).contMDiff
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> intro z
  · rw [show hopfTube k 0 = tube k 0 ∘ fun x : ℝ × ℂ =>
      (x.1, OpenPartialHomeomorph.univBall (0 : ℂ) (√2) x.2) from
        funext fun x => Subtype.ext (hopfTubeFun_zero k x)]
    exact (preserves_sphereOrientation k 0 _).comp
      (Manifold3.preservesAt_univBall (by positivity) z)
      (((tube k).contMDiff_self 0).mdifferentiableAt (by simp))
      ((hD _).mdifferentiableAt (by simp))
  · have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    have hw : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
        (Manifold.sphereEquiv Manifold.swapPairs) :=
      (Manifold.preserves_sphereEquiv_iff 3 Manifold.swapPairs).2
        (by rw [Kirby.det_swapPairs]; norm_num)
    rw [show hopfTube k 1 = Manifold.sphereEquiv Manifold.swapPairs ∘ (tube 0 0 ∘ fun x : ℝ × ℂ =>
      (x.1, OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 2) x.2)) from
        funext fun x => Subtype.ext (hopfTubeFun_one k x)]
    exact (hw _).comp ((preserves_sphereOrientation 0 0 _).comp
        (Manifold3.preservesAt_univBall (by norm_num) z)
        (((tube 0).contMDiff_self 0).mdifferentiableAt (by simp))
        ((hD _).mdifferentiableAt (by simp)))
      ((Manifold.contMDiff_sphereEquiv (E := EuclideanSpace ℝ (Fin 4)) (n := 3)
        Manifold.swapPairs).mdifferentiableAt (by simp))
      ((((tube 0).contMDiff_self 0).comp (hD _)).mdifferentiableAt (by simp))

open Knot.SphereTube Kirby in
/-- The source's right-hand diagram of the unknot, with its data: the Hopf link, a tube with
parallels of linking number `-1` on the surgered circle and `p` on the other, and the twist
exhibit the knot `t ↦ (0, e^{it})` next to the vertex of weight `-1`. -/
theorem isKnotPresentation_edgeGraph_neg_one (p : ℤ) :
    ∃ T : Tube (complexHopf.reindex (Equiv.swap (0 : Fin 2) 1)),
      (edgeGraph p (-1)).IsKnotPresentation 0 T (Manifold.sphereOrientation 3)
        Manifold3.UnknotSurgery.unknotTwist := by
  set σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have he : greatCircle = (complexHopf.reindex σ).sublink (Fin.succAboveEmb 0) := by
    refine Link.ext fun k t => ?_
    rw [Subsingleton.elim k 0]
    exact (complexHopf_zero t).symm
  obtain ⟨T, hT, hp, hsame⟩ : ∃ T : Tube (complexHopf.reindex σ),
      T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      (T.corePair 0).sphereLinkingNumber 0 1 = p ∧
      ∀ i, i ≠ 0 → ∀ x, T i x = hopfTube (-1) (σ i) x :=
    Knot.Tube.exists_reframe ((hopfTube (-1)).sublink σ.toEmbedding)
      (fun i => preservesOrientation_hopfTube (-1) (σ i)) 0 p
  have h1 : ∀ x, T 1 x = hopfTube (-1) 0 x := fun x => (hsame 1 one_ne_zero x).trans (by
    rw [Equiv.swap_apply_right])
  refine ⟨T, ⟨isChainedLink_of_isotopic_complexHopf (by simp [edgeGraph, SimpleGraph.starGraph]) σ
      (Link.IsotopicB.refl _), Fin.forall_fin_two.2 ⟨hp, ?_⟩⟩, hT,
    linkingMatrix_edgeGraph_succAbove _ _ _, ?_⟩
  · rw [Knot.Tube.corePair_congr (T := hopfTube (-1)) (i := 0) h1]
    exact sphereLinkingNumber_corePair_hopfTube (-1) 0
  · have key : ∀ {K : Link (𝓡 3) S3 1} (e : greatCircle = K),
        Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) (e ▸ tube (-1) : Tube K) 0 1
          (Manifold.sphereOrientation 3) Manifold3.UnknotSurgery.unknotTwist ∧
        ∀ i x, (e ▸ tube (-1) : Tube K) i x = tube (-1) i x := by
      rintro K rfl
      exact ⟨Manifold3.UnknotSurgery.isSurgeryMap_unknotTwist, fun _ _ => rfl⟩
    refine (key he).1.of_univBall (R := fun _ => √2) (fun _ => by positivity) fun i x => ?_
    rw [(key he).2, Subsingleton.elim i 0]
    exact (h1 x).trans (Subtype.ext (hopfTubeFun_zero (-1) x))

open Knot.SphereTube Kirby in
/-- The twist fixes the circle `t ↦ (0, e^{it})`. -/
theorem unknotTwist_complexHopf_one :
    ∀ t, Manifold3.UnknotSurgery.unknotTwist (complexHopf 1 t) = complexHopf 1 t := by
  intro t
  have hm : complexHopf 1 t ∈ greatCircle.complement := by
    rw [Link.mem_complement]
    intro i s h
    rw [Subsingleton.elim i 0, ← complexHopf_zero] at h
    exact absurd (complexHopf.injective h).1 (by decide)
  rw [show complexHopf 1 t = ((⟨_, hm⟩ : greatCircle.complement) : S3) from rfl,
    Manifold3.UnknotSurgery.unknotTwist_coe]
  apply Subtype.ext
  have hz : zCoord (complexHopf 1 t : EuclideanSpace ℝ (Fin 4)) = 0 := by
    simp [coe_complexHopf_one, zCoord]
    rfl
  refine ext_zCoord_wCoord ?_ ?_
  · refine (Manifold3.UnknotSurgery.zCoord_twistFun _ _).trans ?_
    rw [hz, zero_mul]
  · exact Manifold3.UnknotSurgery.wCoord_twistFun _ _

open Kirby in
/-- On the vertex of weight `-1` sits a plumbed knot of the 3-sphere. -/
theorem isPlumbedKnot_edgeGraph_neg_one (p : ℤ) :
    IsPlumbedKnot (edgeGraph p (-1)) 0 (complexHopf.component 1) := by
  obtain ⟨T, hT⟩ := isKnotPresentation_edgeGraph_neg_one p
  refine ⟨_, T, _, hT, ?_⟩
  rw [carrier_one, carrier_one, ← Set.range_comp]
  exact congrArg Set.range (funext fun t => (unknotTwist_complexHopf_one t).symm)

/-- The plumbed knot of the point of weight `-1` is an unknot. -/
theorem complexHopf_component_one_isotopic_unknot :
    (Kirby.complexHopf.component 1).IsotopicB unknot.toSphere := by
  have h := Kirby.isotopic_reindex_swap_complexHopf.component 0
  refine (Link.IsotopicB.of_eq ?_).trans (h.trans (Link.IsotopicB.of_eq ?_))
  · exact Link.ext fun _ _ => rfl
  · rw [← Surgery.Unknot.greatCircle_eq_unknot_toSphere]
    refine Link.ext fun k t => ?_
    rw [Subsingleton.elim k 0]
    exact Kirby.complexHopf_zero t

/-- On the source's right-hand diagram of the unknot the graph framing is `p + 1` from the
Seifert framing. -/
theorem graphFraming_edgeGraph (p : ℤ) {L : Link (𝓡 3) S3 2} {T : Tube L} {φ : S3 → S3}
    (h : (edgeGraph p (-1)).IsKnotPresentation 0 T (Manifold.sphereOrientation 3) φ)
    {K : Link (𝓡 3) S3 1} (U : Tube K)
    (hU : U.PreservesOrientation (Manifold.sphereOrientation 3))
    (hUg : ∀ i x, U i x = φ (T 0 x)) : (U.corePair 0).sphereLinkingNumber 0 1 = p + 1 := by
  obtain ⟨⟨hL, hf⟩, hT, -, hφ⟩ := h
  obtain ⟨β, hβ1, hβ⟩ := hφ.exists_mulVec_eq_single hT U hU hUg
  rw [funext hf] at hβ
  have hl : L.sphereLinkingNumber 0 1 * L.sphereLinkingNumber 0 1 = 1 := by
    have h1 : (L.sphereLinkingNumber 0 1).natAbs = 1 := by
      classical
      exact (hL.natAbs_sphereLinkingNumber (show (0 : Fin 2) ≠ 1 by decide)).trans
        (if_pos (by simp [edgeGraph, SimpleGraph.starGraph]))
    rcases Int.natAbs_eq (L.sphereLinkingNumber 0 1) with e | e <;> rw [e, h1] <;> rfl
  have h0 := congrFun hβ 0
  have h1 := congrFun hβ 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Link.linkingMatrix, edgeGraph, hβ1,
    L.sphereLinkingNumber_symm 1 0] at h0 h1
  have hb : β 1 = L.sphereLinkingNumber 0 1 := by linarith
  rw [hb, hl] at h0
  linarith

/-- For all weights of an edge the component of an end is a knot in some oriented manifold, the
plumbed manifold of the other end. -/
theorem exists_isKnotPresentation_edge (a b : ℤ) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M)
      (T : Tube Kirby.complexHopf) (φ : S3 → M),
      (edgeGraph a b).IsKnotPresentation 0 T o φ := by
  obtain ⟨T, hT, hf⟩ :=
    Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq Kirby.complexHopf ![a, b]
  obtain ⟨o, hs⟩ := Manifold3.exists_isOrientedDehnSurgery (Manifold.sphereOrientation 3)
    (T.sublink (Fin.succAboveEmb 0)) (fun i => hT _)
    (p := 0) (q := 1) (r := fun _ => -1) (s := fun _ => 0) (fun _ => by simp)
  obtain ⟨φ, hφ⟩ := (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ o).1 hs
  exact ⟨_, inferInstance, inferInstance, inferInstance, o, T, φ,
    ⟨isChainedLink_complexHopf, hf⟩, hT, linkingMatrix_edgeGraph_succAbove _ _ _, hφ⟩

/-- Next to a vertex of weight other than `±1` there is no plumbed knot: the surgery does not
give the 3-sphere back. -/
theorem not_isPlumbedKnot_edgeGraph (p : ℤ) {m : ℤ} (hm : m ≠ 1) (hm' : m ≠ -1)
    (K : Link (𝓡 3) S3 1) : ¬ IsPlumbedKnot (edgeGraph p m) 0 K := by
  rintro ⟨L, T, g, ⟨⟨-, hfr⟩, -, -, hg⟩, -⟩
  have : SimplyConnectedSpace S3 :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have h := hg.eq_one_or_eq_neg_one_of_simplyConnectedSpace
  have e : ((T.sublink (Fin.succAboveEmb 0)).corePair 0).sphereLinkingNumber 0 1 = m := by
    rw [Knot.Tube.corePair_congr (T := T) (T' := T.sublink (Fin.succAboveEmb 0)) (i := 1)
      (i' := 0) fun _ => rfl]
    exact hfr 1
  rw [e] at h
  exact h.elim hm hm'

/-- A plumbed knot enters through its image only. -/
theorem isPlumbedKnot_congr {s : ℕ} {Γ : Graph (s + 1)} {v : Fin (s + 1)}
    {K K' : Link (𝓡 3) S3 1}
    (h : K.carrier = K'.carrier) : IsPlumbedKnot Γ v K ↔ IsPlumbedKnot Γ v K' := by
  unfold IsPlumbedKnot
  rw [h]

/-- The group of a plumbing link of an edge is commutative: it is the Hopf link. -/
theorem IsChainedLink.mul_comm_fundamentalGroup_complement {G : SimpleGraph (Fin 2)}
    {L : Link (𝓡 3) S3 2} (hL : IsChainedLink G L) (x : L.complement)
    (a b : FundamentalGroup L.complement x) : a * b = b * a := by
  obtain ⟨-, L', σ, hiso, hstep⟩ := hL
  obtain ⟨ψ, -, -, hψ⟩ := hiso.exists_diffeomorph_family_sphere
  obtain ⟨T₁, j, -, hm₁⟩ := (hstep 1).2 one_ne_zero
  obtain rfl : j = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 j.isLt)
  let T : Tube (L'.component (σ 0)) :=
    T₁.sublink ⟨fun _ => ⟨0, Nat.one_pos⟩, fun k k' _ => Subsingleton.elim k k'⟩
  have hm : Set.range (L' (σ 1)) = Set.range ((T.meridian 0) 0) := by
    rw [carrier_one, carrier_one] at hm₁
    exact hm₁
  have hK : (L'.component (σ 0)).IsotopicB Knot.SphereTube.greatCircle :=
    ((hstep 0).1 rfl).trans (Link.IsotopicB.of_eq
      Surgery.Unknot.greatCircle_eq_unknot_toSphere.symm)
  obtain ⟨Φ, T', hT', -, -⟩ := Tube.exists_mapDiffeo_of_isotopic_sphere hK T
  obtain ⟨A, hA, hAm⟩ : ∃ A : Tube Knot.SphereTube.greatCircle,
      A.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      Set.range ((A.meridian 0) 0) = Set.range ((T'.meridian 0) 0) := by
    rcases lt_or_gt_of_ne (T'.frameDet_ne_zero 0 (0, 0)) with h | h
    · refine ⟨T'.conj, ?_, ?_⟩
      · rw [Tube.preservesOrientation_sphere_iff_sphereLinkingNumber_meridianPair]
        intro i
        rw [Subsingleton.elim i 0, Tube.meridianPair_conj, Link.sphereLinkingNumber_reorient,
          T'.sphereLinkingNumber_meridianPair_of_frameDet_neg 0 h]
        rfl
      · refine Set.Subset.antisymm ?_ ?_ <;> rintro _ ⟨θ, rfl⟩ <;> refine ⟨-θ, ?_⟩
        · change T' 0 _ = T' 0 _
          simp [Tube.discConj_apply, ← Complex.exp_conj]
        · change T' 0 _ = T' 0 _
          simp [Tube.discConj_apply, ← Complex.exp_conj]
    · refine ⟨T', ?_, rfl⟩
      rw [Tube.preservesOrientation_sphere_iff_sphereLinkingNumber_meridianPair]
      intro i
      rw [Subsingleton.elim i 0, T'.sphereLinkingNumber_meridianPair_of_frameDet_pos 0 h]
  obtain ⟨Ξ, -, hΞ⟩ := A.exists_diffeomorph_twist_sphere (Knot.SphereTube.tube 0) hA
    (fun i => Knot.SphereTube.preserves_sphereOrientation 0 i)
  obtain ⟨χ, -, -, hχ⟩ :=
    (Knot.SphereTube.isotopic_meridianPair_complexHopf 0).exists_diffeomorph_family_sphere
  set ξ : S3 ≃ₜ S3 := ((ψ 1).toHomeomorph.trans Φ.toHomeomorph).trans
    (Ξ.toHomeomorph.trans (χ 1).toHomeomorph)
  have h0 : ∀ t, ξ (L (σ 0) t) = Kirby.complexHopf 0 t := by
    intro t
    change χ 1 (Ξ (Φ (ψ 1 (L (σ 0) t)))) = _
    rw [hψ]
    have e : Φ (L' (σ 0) t) = A 0 (t, 0) := by
      rw [A.core, ← T'.core, hT']
      exact congrArg Φ (T.core _ t).symm
    have e2 := hΞ 0 t 0 (by simp)
    rw [Tube.twist_apply, mul_zero] at e2
    rw [e, e2, (Knot.SphereTube.tube 0).core]
    exact hχ 0 t
  have h1 : ∀ θ : ℝ, ∃ θ' : ℝ, ξ (L (σ 1) θ) = Kirby.complexHopf 1 θ' := by
    intro θ
    have hx : L' (σ 1) θ ∈ Set.range ((T.meridian 0) 0) := hm ▸ Set.mem_range_self θ
    obtain ⟨s, hs⟩ := hx
    have hx' : Φ (L' (σ 1) θ) ∈ Set.range ((A.meridian 0) 0) := by
      rw [hAm]
      exact ⟨s, (hT' 0 _).trans (congrArg Φ hs)⟩
    obtain ⟨u, hu⟩ := hx'
    refine ⟨u, ?_⟩
    change χ 1 (Ξ (Φ (ψ 1 (L (σ 1) θ)))) = _
    rw [hψ, ← hu]
    have e2 := hΞ 0 0 (Complex.exp (u * Complex.I)) (by simp)
    rw [Tube.twist_apply] at e2
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul] at e2
    change χ 1 (Ξ (A 0 (0, _))) = _
    rw [e2]
    exact hχ 1 u
  have hsub : ξ '' L.carrier ⊆ Kirby.complexHopf.carrier := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨i, t, rfl⟩ := Link.mem_carrier.1 hy
    obtain ⟨k, rfl⟩ := σ.surjective i
    fin_cases k
    · exact h0 t ▸ Link.apply_mem_carrier _ 0 t
    · obtain ⟨u, hu⟩ := h1 t
      exact hu ▸ Link.apply_mem_carrier _ 1 u
  have himg : ξ '' L.carrier = Kirby.complexHopf.carrier := by
    refine Set.Subset.antisymm hsub fun y hy => ?_
    obtain ⟨k, u, rfl⟩ := Link.mem_carrier.1 hy
    fin_cases k
    · exact h0 u ▸ Set.mem_image_of_mem _ (Link.apply_mem_carrier _ _ _)
    · have hc1 : Set.range (fun θ => Φ (L' (σ 1) θ)) = Set.range ((A.meridian 0) 0) := by
        rw [hAm, Set.range_comp' Φ, hm, ← Set.range_comp]
        exact congrArg Set.range (funext fun s => (hT' 0 _).symm)
      obtain ⟨θ, hθ⟩ : (A.meridian 0) 0 u ∈ Set.range fun θ => Φ (L' (σ 1) θ) := by
        rw [hc1]; exact ⟨u, rfl⟩
      refine ⟨_, Link.apply_mem_carrier L (σ 1) θ, ?_⟩
      change χ 1 (Ξ (Φ (ψ 1 (L (σ 1) θ)))) = _
      rw [hψ]
      have e2 := hΞ 0 0 (Complex.exp (u * Complex.I)) (by simp)
      rw [Tube.twist_apply] at e2
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul] at e2
      rw [show Φ (L' (σ 1) θ) = A 0 (0, Complex.exp (u * Complex.I)) from hθ, e2]
      exact hχ 1 u
  obtain ⟨e⟩ := Knot.nonempty_homeomorph_compl_of_image_eq ξ himg
  have key : ∀ (y : Kirby.complexHopf.complement) (p q : FundamentalGroup _ y), p * q = q * p :=
    fun y p q => by
      apply (Kirby.hopfGroupEquiv y).injective
      rw [map_mul, map_mul, mul_comm]
  exact FundamentalGroup.commute_of_homeomorph e key x a b

/-- The group of every plumbed knot of a point is commutative, whatever its weight. -/
theorem IsPlumbedKnot.mul_comm_fundamentalGroup_compl {q m : ℤ} {K : Link (𝓡 3) S3 1}
    (hK : IsPlumbedKnot (edgeGraph q m) 0 K) (x : ↥(K.carrierᶜ))
    (a b : FundamentalGroup ↥(K.carrierᶜ) x) : a * b = b * a := by
  obtain ⟨L, T, g, ⟨⟨hpl, -⟩, -, -, hg⟩, hcar⟩ := hK
  let e₀ : Fin 1 ↪ Fin 2 := ⟨fun _ => 0, fun i j _ => Subsingleton.elim i j⟩
  have hoff : ∀ i p, T.sublink e₀ i p ∈ (L.sublink (Fin.succAboveEmb 0)).complement := by
    intro i p
    rw [Link.mem_complement]
    intro k s h
    have h' : L (Fin.succ k) s = T 0 p := h
    rw [← T.core] at h'
    exact absurd (T.injective (s := s) (t := p.1) (w := 0) (w' := p.2) h').1 (Fin.succ_ne_zero k)
  obtain ⟨K₁, TK, hTK⟩ := hg.exists_tube (T.sublink e₀) hoff
  have hinjOn := hg.injOn
  obtain ⟨-, -, h, r, s, he, -, ⟨oU, -, hho'⟩, hhs, hho, hcov, hdet, hglue, hinj, hcore⟩ := hg
  have hbh : ∀ i z, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h i) z) := fun i z =>
    Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho i z)
  obtain ⟨C, TC, hTC⟩ := Manifold3.SurgeryData.exists_tube
    (T := T.sublink (Fin.succAboveEmb 0)) (p := (0 : Fin 1 → ℤ)) (q := (1 : Fin 1 → ℤ))
    he.isEmbedding hhs hbh hdet hglue
  have hC : ∀ i t, C i t = h i (t, 0) := fun i t => by rw [← TC.core, hTC]
  have hr := Manifold3.SurgeryData.range_eq_complement
    (T := T.sublink (Fin.succAboveEmb 0)) (p := (0 : Fin 1 → ℤ)) (q := (1 : Fin 1 → ℤ))
    he.isInducing (fun i => (hhs i).continuous) hcov hglue hC
  have hK₁ : ∀ t, K₁ 0 t = g (L 0 t) := fun t => by
    rw [← TK.core, hTK]
    exact congrArg g (T.core 0 t)
  have hoff' : ∀ t, L 0 t ∈ (L.sublink (Fin.succAboveEmb 0)).complement := fun t => by
    rw [← T.core]
    exact hoff 0 (t, 0)
  have hne : ∀ t u, K₁ 0 t ≠ C 0 u := fun t u e => by
    rw [hK₁, hC] at e
    exact hcore 0 u ⟨⟨_, hoff' t⟩, e⟩
  let Q : Link (𝓡 3) S3 2 :=
    { toFun := ![K₁ 0, C 0]
      contMDiff' := Fin.forall_fin_two.2 ⟨K₁.contMDiff 0, C.contMDiff 0⟩
      periodic' := Fin.forall_fin_two.2 ⟨K₁.periodic 0, C.periodic 0⟩
      mfderiv_ne_zero' := Fin.forall_fin_two.2 ⟨K₁.mfderiv_ne_zero 0, C.mfderiv_ne_zero 0⟩
      injective' := fun i j u v e => by
        fin_cases i <;> fin_cases j
        · exact ⟨rfl, (K₁.injective e).2⟩
        · exact absurd e (hne u v)
        · exact absurd e.symm (hne v u)
        · exact ⟨rfl, (C.injective e).2⟩ }
  obtain ⟨TQ, -, -⟩ := Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq Q fun _ => 0
  have hsub : ∀ y : L.complement,
      (y : S3) ∈ (L.sublink (Fin.succAboveEmb 0)).complement := fun y => by
    rw [Link.mem_complement]
    exact fun k => (L.mem_complement _).1 y.2 _
  let incl : L.complement → (L.sublink (Fin.succAboveEmb 0)).complement := fun y =>
    ⟨y, hsub y⟩
  have hincl : Topology.IsEmbedding incl :=
    Topology.IsEmbedding.subtypeVal.codRestrict _ hsub
  have hrange : Set.range
      ((fun y : (L.sublink (Fin.succAboveEmb 0)).complement => g y) ∘ incl) =
      (Q.complementOf Finset.univ : Set S3) := by
    ext z
    change _ ↔ z ∈ Q.complementOf Finset.univ
    rw [Link.mem_complementOf]
    constructor
    · rintro ⟨y, rfl⟩ i - t e
      fin_cases i
      · refine (L.mem_complement _).1 y.2 0 t (hinjOn (hoff' t) (hsub y) ?_)
        rw [← hK₁]
        exact e
      · exact hcore 0 t ⟨incl y, by rw [← hC]; exact e.symm⟩
    · intro hz
      have hz' : z ∈ Set.range fun y : (L.sublink (Fin.succAboveEmb 0)).complement => g y := by
        rw [hr]
        change z ∈ C.complement
        rw [Link.mem_complement]
        intro i t e
        rw [Subsingleton.elim i 0] at e
        exact hz 1 (Finset.mem_univ _) t e
      obtain ⟨y, rfl⟩ := hz'
      have hy : (y : S3) ∈ L.complement := by
        rw [Link.mem_complement]
        intro i t e
        induction i using Fin.cases with
        | zero => exact hz 0 (Finset.mem_univ _) t ((hK₁ t).trans (congrArg g e))
        | succ k => exact ((L.sublink (Fin.succAboveEmb 0)).mem_complement _).1 y.2 k t e
      exact ⟨⟨y, hy⟩, rfl⟩
  let Φ : L.complement ≃ₜ Q.complementOf Finset.univ :=
    (he.isEmbedding.comp hincl).toHomeomorph.trans (Homeomorph.setCongr hrange)
  have hKc : K.carrierᶜ = (Q.complementOf ({0} : Finset (Fin 2)) : Set S3) := by
    ext z
    change z ∉ K.carrier ↔ z ∈ Q.complementOf {0}
    rw [Link.mem_complementOf, hcar, carrier_one]
    simp only [Set.mem_image, Set.mem_range, Finset.mem_singleton, forall_eq]
    refine ⟨fun hz t e => hz ⟨_, ⟨t, rfl⟩, (hK₁ t).symm.trans e⟩, ?_⟩
    rintro hz ⟨_, ⟨t, rfl⟩, e⟩
    exact hz t ((hK₁ t).trans e)
  have : SimplyConnectedSpace S3 :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hpc : PathConnectedSpace (Q.complementOf ({0} : Finset (Fin 2))) :=
    isPathConnected_iff_pathConnectedSpace.1 (TQ.isPathConnected_complementOf _)
  let p₀ : L.complement :=
    ⟨T 0 (0, 1), T.mem_complement 0 0 one_ne_zero⟩
  have hsurj := TQ.map_inclusionOf_surjective (Finset.subset_univ ({0} : Finset (Fin 2))) (Φ p₀)
  have hcomm : ∀ (y : Q.complementOf ({0} : Finset (Fin 2))) (p q : FundamentalGroup _ y),
      p * q = q * p := by
    intro y p q
    refine FundamentalGroup.mul_comm_of_path (PathConnectedSpace.somePath
      (Q.inclusionOf (Finset.subset_univ ({0} : Finset (Fin 2))) (Φ p₀)) y) (fun p q => ?_) p q
    obtain ⟨p', rfl⟩ := hsurj p
    obtain ⟨q', rfl⟩ := hsurj q
    rw [← map_mul, ← map_mul, FundamentalGroup.commute_of_homeomorph Φ.symm
      (fun y p q => hpl.mul_comm_fundamentalGroup_complement y p q) _ p' q']
  exact FundamentalGroup.commute_of_homeomorph (Homeomorph.setCongr hKc) hcomm x a b

/-- The trefoil is not the plumbed knot of a tree with two vertices. -/
theorem not_isPlumbedKnot_edgeGraph_trefoil (p m : ℤ) (h : Int.gcd 3 2 = 1) :
    ¬ IsPlumbedKnot (edgeGraph p m) 0 (torusKnot 3 2 h) := by
  intro hK
  obtain ⟨x, a, b, hab⟩ := SphereTrefoil.exists_mul_ne_mul_fundamentalGroup_compl_range_curve
  have e : (Set.range SphereTrefoil.curve)ᶜ = (torusKnot 3 2 h).carrierᶜ := by
    rw [carrier_one, Kirby.range_torusKnot_three_two]
  exact hab (FundamentalGroup.commute_of_homeomorph (Homeomorph.setCongr e)
    hK.mul_comm_fundamentalGroup_compl x a b)

/-! ### The graph framing -/

/-- Changing the weight of the distinguished vertex changes only the graph framing: the plumbed
knots stay the same. -/
theorem isPlumbedKnot_iff_of_weight_eq {s : ℕ} {Γ Γ' : Graph (s + 1)} {v₀ : Fin (s + 1)}
    (hG : Γ.graph = Γ'.graph) (hw : ∀ i, i ≠ v₀ → Γ.weight i = Γ'.weight i)
    (K : Link (𝓡 3) S3 1) : IsPlumbedKnot Γ v₀ K ↔ IsPlumbedKnot Γ' v₀ K := by
  suffices key : ∀ {Γ Γ' : Graph (s + 1)}, Γ.graph = Γ'.graph →
      (∀ i, i ≠ v₀ → Γ.weight i = Γ'.weight i) → IsPlumbedKnot Γ v₀ K → IsPlumbedKnot Γ' v₀ K from
    ⟨key hG hw, key hG.symm fun i hi => (hw i hi).symm⟩
  rintro Γ Γ' hG hw ⟨L, T, φ, ⟨⟨hL, hf⟩, hT, hM, hφ⟩, hK⟩
  obtain ⟨T', hT', hv, hsame⟩ := T.exists_reframe hT v₀ (Γ'.weight v₀)
  have hd : Γ'.deleteVertex v₀ = Γ.deleteVertex v₀ := by
    simp only [Graph.deleteVertex, hG, Graph.mk.injEq, true_and]
    exact funext fun i => (hw _ (Fin.succAbove_ne v₀ i)).symm
  refine ⟨L, T', φ, ⟨⟨hG ▸ hL, fun i => ?_⟩, hT', ?_⟩, hK⟩
  · rcases eq_or_ne i v₀ with rfl | hi
    · exact hv
    · rw [Knot.Tube.corePair_congr (T := T) (T' := T') (i := i) (i' := i) (hsame i hi), hf i,
        hw i hi]
  · rw [hd]
    refine ⟨hM, ?_⟩
    have := hφ.of_equiv (T'.sublink (Fin.succAboveEmb v₀)) (Equiv.refl _) fun i x =>
      hsame _ (Fin.succAbove_ne v₀ i) x
    simpa using this

/-- The graph framing measured from the Seifert framing.  In a presentation of a leaf of weight
`m` at `v` the image of the component of the leaf is a knot whose linking number with the image of
its parallel is the surgery coefficient of the one weight `m` at `v`. -/
theorem Graph.IsKnotPresentation.seifertCoefficient_eq {s : ℕ} {Γ : Graph s} {v : Fin s} {m : ℤ}
    {L : Link (𝓡 3) S3 (s + 1)} {T : Tube L} {φ : S3 → S3}
    (h : (Γ.attachChain v ![m]).IsKnotPresentation (Fin.last s) T
      (Manifold.sphereOrientation 3) φ) :
    ∃ (K : Link (𝓡 3) S3 1) (U : Tube K), (∀ i x, U i x = φ (T (Fin.last s) x)) ∧
      U.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      Γ.seifertCoefficient v ![m] =
        (((U.corePair 0).sphereLinkingNumber 0 1 : ℚ) : WithTop ℚ) := by
  classical
  obtain ⟨⟨hL, hf⟩, hT, hM, hφ⟩ := h
  obtain ⟨K, U, hU, hUg⟩ := hφ.exists_pushedTube hT (Fin.succAbove_ne (Fin.last s))
  refine ⟨K, U, hUg, hU, ?_⟩
  obtain ⟨β, hβ1, hβ⟩ := hφ.exists_mulVec_eq_single hT U hU hUg
  rw [funext hf] at hβ
  set G := Γ.attachChain v ![m]
  set B := L.linkingMatrix G.weight with hB
  set k := (U.corePair 0).sphereLinkingNumber 0 1
  have hin : ∀ i j : Fin s, B i.castSucc j.castSucc = Γ.linkingMatrix i j := by
    intro i j
    have h1 := congrFun (congrFun hM i) j
    simp only [Link.linkingMatrix, Matrix.of_apply, Link.sphereLinkingNumber_sublink,
      Fin.succAboveEmb_apply, Fin.succAbove_last, Graph.deleteVertex, Function.comp_apply,
      Graph.linkingMatrix, SimpleGraph.comap_adj] at h1
    simp only [hB, Link.linkingMatrix, Matrix.of_apply, Fin.castSucc_inj, h1, Graph.linkingMatrix]
    split_ifs with e e' e'' <;> try rfl
    · exact Graph.weight_attachChain_castAdd ..
    · exact absurd ((Graph.adj_attachChain_castAdd_castAdd ..).1 e') e''
    · rename_i e''
      exact absurd ((Graph.adj_attachChain_castAdd_castAdd ..).2 e'') e'
  have hout : ∀ i : Fin s, (B i.castSucc (Fin.last s)).natAbs = if i = v then 1 else 0 := by
    intro i
    have hne : i.castSucc ≠ Fin.last s := (Fin.castSucc_lt_last i).ne
    rw [hB, Link.linkingMatrix, Matrix.of_apply, if_neg hne,
      hL.natAbs_sphereLinkingNumber hne]
    exact if_congr ((Graph.adj_attachChain_castAdd_natAdd (j := (0 : Fin 1)) ..).trans
      (by simp)) rfl rfl
  set ε := B v.castSucc (Fin.last s)
  have hε : ε * ε = 1 := by
    have := hout v
    rw [if_pos rfl] at this
    rcases Int.natAbs_eq ε with e | e <;> rw [e, this] <;> rfl
  have hcol : ∀ i : Fin s, B i.castSucc (Fin.last s) = if i = v then ε else 0 := fun i => by
    split_ifs with e
    · rw [e]
    · simpa [e] using hout i
  have hrow : ∀ i : Fin s, B (Fin.last s) i.castSucc = if i = v then ε else 0 := fun i => by
    rw [← hcol i]
    exact (L.linkingMatrix_isSymm G.weight).apply _ _
  have hlast : B (Fin.last s) (Fin.last s) = m := by
    rw [hB, Link.linkingMatrix, Matrix.of_apply, if_pos rfl]
    exact Fin.append_right (fun a => Γ.weight a) ![m] 0
  set x : Fin s → ℚ := fun i => ((-(ε * β i.castSucc) : ℤ) : ℚ)
  have hx : (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ)).mulVec x = Pi.single v 1 := by
    funext i
    have h1 := congrFun hβ i.castSucc
    rw [Pi.single_eq_of_ne (Fin.castSucc_lt_last i).ne, Matrix.mulVec, dotProduct,
      Fin.sum_univ_castSucc, hβ1, hcol, mul_one] at h1
    simp only [hin] at h1
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, x]
    rw [show (∑ j, (Γ.linkingMatrix i j : ℚ) * ((-(ε * β j.castSucc) : ℤ) : ℚ)) =
      ((-(ε * ∑ j, Γ.linkingMatrix i j * β j.castSucc) : ℤ) : ℚ) by
        push_cast
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring]
    rw [eq_neg_of_add_eq_zero_left h1, Pi.single_apply]
    split_ifs <;> simp [hε]
  have hk : k = m + ε * β v.castSucc := by
    have h1 := congrFun hβ (Fin.last s)
    rw [Pi.single_eq_same, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, hβ1, hlast,
      mul_one] at h1
    simp only [hrow, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
    linarith
  rw [Γ.seifertCoefficient_eq_of_mulVec_eq_single (by simp [chainPair]) hx, hk]
  simp [chainFraction, chainPair, x]

/-- A continued fraction with entries at most `-2` that equals `-m` for a whole number `m` is the
single entry `-m`. -/
theorem eq_singleton_of_chainFraction_eq {l : ℕ} {k : Fin (l + 1) → ℤ} (hk : ∀ i, k i ≤ -2)
    {m : ℤ} (h : chainFraction (List.ofFn k) = m) : l = 0 ∧ k 0 = m := by
  cases l with
  | zero =>
    simp [chainFraction, chainPair] at h
    exact ⟨rfl, by exact_mod_cast h⟩
  | succ l =>
    have h1 := chainFraction_lt_neg_one (fun i : Fin (l + 1) => k i.succ) fun i => hk _
    rw [List.ofFn_succ, chainFraction_cons _ (by linarith)] at h
    set c := chainFraction (List.ofFn fun i : Fin (l + 1) => k i.succ)
    have h2 : c * c⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
    have h3 : ((k 0 - m : ℤ) : ℚ) = c⁻¹ := by push_cast; linarith
    have h4 : -1 < c⁻¹ := by nlinarith
    have h5 : c⁻¹ < 0 := inv_lt_zero.2 (by linarith)
    rw [← h3] at h4 h5
    have h4' : -1 < k 0 - m := by exact_mod_cast h4
    have h5' : k 0 - m < 0 := by exact_mod_cast h5
    omega

/-- The source's trefoil: the leaf at the centre of the tree `-1; -2, -3` is the right-handed
trefoil of the 3-sphere. -/
theorem isPlumbedKnot_trefoil (h : Int.gcd (2 : ℕ) (3 : ℕ) = 1) :
    IsPlumbedKnot ((twoLegStar ![-2] ![-3]).attachChain (starCentre 0 0) ![0]) (Fin.last 3)
      (torusKnot (2 : ℕ) (3 : ℕ) h) := by
  obtain ⟨l₁, l₂, k₁, k₂, ⟨hk₁, hk₂, α, β, he, h1, h2⟩, -, hK⟩ :=
    exists_isTorusKnotLegs_isPlumbedKnot le_rfl (Nat.le_succ 2) h
  obtain ⟨rfl, rfl⟩ : α = 1 ∧ β = 1 := by omega
  obtain ⟨rfl, e1⟩ := eq_singleton_of_chainFraction_eq hk₁ (m := -2) (by rw [h1]; norm_num)
  obtain ⟨rfl, e2⟩ := eq_singleton_of_chainFraction_eq hk₂ (m := -3) (by rw [h2]; norm_num)
  obtain rfl : k₁ = ![-2] := funext fun i => by rw [Fin.fin_one_eq_zero i]; exact e1
  obtain rfl : k₂ = ![-3] := funext fun i => by rw [Fin.fin_one_eq_zero i]; exact e2
  exact hK

/-- The source's trefoil with its framing: for every weight `p` of the leaf the tree
`-1; -2, -3, p` has a presentation, and in each the graph framing is `p + 6` from the Seifert
framing. -/
theorem graphFraming_trefoil (p : ℤ) :
    (∃ (L : Link (𝓡 3) S3 4) (T : Tube L) (φ : S3 → S3),
      ((twoLegStar ![-2] ![-3]).attachChain (starCentre 0 0) ![p]).IsKnotPresentation (Fin.last 3) T
        (Manifold.sphereOrientation 3) φ) ∧
    ∀ (L : Link (𝓡 3) S3 4) (T : Tube L) (φ : S3 → S3),
      ((twoLegStar ![-2] ![-3]).attachChain (starCentre 0 0) ![p]).IsKnotPresentation (Fin.last 3) T
        (Manifold.sphereOrientation 3) φ →
      ∃ (K : Link (𝓡 3) S3 1) (U : Tube K), (∀ i x, U i x = φ (T (Fin.last 3) x)) ∧
        (U.corePair 0).sphereLinkingNumber 0 1 = p + 6 := by
  refine ⟨?_, fun L T φ h => ?_⟩
  · obtain ⟨L, T, φ, h, -⟩ := (isPlumbedKnot_iff_of_weight_eq (Γ := (twoLegStar ![-2] ![-3]).attachChain (starCentre 0 0) ![0])
      (Γ' := (twoLegStar ![-2] ![-3]).attachChain (starCentre 0 0) ![p]) (v₀ := Fin.last 3) rfl (fun i hi => by
        fin_cases i <;> first | rfl | exact absurd rfl hi) _).1 (isPlumbedKnot_trefoil (by decide))
    exact ⟨L, T, φ, h⟩
  obtain ⟨K, U, hUg, -, hk⟩ := Graph.IsKnotPresentation.seifertCoefficient_eq
    (Γ := twoLegStar ![-2] ![-3]) (v := starCentre 0 0) (m := p) h
  refine ⟨K, U, hUg, ?_⟩
  have hM : (twoLegStar (l₁ := 0) (l₂ := 0) ![-2] ![-3]).linkingMatrix =
      !![-1, 1, 1; 1, -2, 0; 1, 0, -3] := by
    ext i j
    simp only [Graph.linkingMatrix, Matrix.of_apply, twoLegStar, Graph.attachChain,
      SimpleGraph.sup_adj, SimpleGraph.map_adj, SimpleGraph.edge_adj, SimpleGraph.bot_adj,
      SimpleGraph.pathGraph_adj, false_and, false_or, exists_false]
    fin_cases i <;> fin_cases j <;> decide
  rw [Graph.seifertCoefficient_eq_of_mulVec_eq_single _ (by simp [chainPair])
      (x := ![-6, -3, -2]) (by
        rw [hM, show starCentre 0 0 = (0 : Fin 3) from rfl]
        funext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num),
    WithTop.coe_inj] at hk
  simp [chainFraction, chainPair, starCentre] at hk
  have : ((U.corePair 0).sphereLinkingNumber 0 1 : ℚ) = ((p + 6 : ℤ) : ℚ) := by
    push_cast
    linarith
  exact_mod_cast this

/-- The surgery diagram of the source's Brieskorn sphere `Σ(2, 3, 7)`: the star with a centre
and three legs has a chained link of unknots. -/
theorem exists_isChainedLink_brieskorn :
    ∃ L : Link (𝓡 3) S3 4,
      IsChainedLink ((twoLegStar ![-2] ![-3]).attachChain (starCentre 0 0) ![-7]).graph L :=
  match isPlumbedKnot_trefoil (by decide) with
  | ⟨L, _, _, ⟨⟨hL, _⟩, _⟩, _⟩ => ⟨L, hL⟩

/-! ### Presentations of plumbed manifolds -/

/-- The point with weight `m`. -/
def pointGraph (m : ℤ) : Graph 1 where
  graph := ⊥
  weight _ := m

open Knot.SphereTube in
/-- The great circle with its `-1` times twisted tube and the twist present the 3-sphere, with its
orientation, as the plumbing of the point of weight `-1`. -/
theorem isPlumbingPresentation_pointGraph_neg_one :
    (pointGraph (-1)).IsPlumbingPresentation (tube (-1)) (Manifold.sphereOrientation 3)
      Manifold3.UnknotSurgery.unknotTwist := by
  refine ⟨⟨(isChainedLink_fin_one_iff _ _).2
    (Link.IsotopicB.of_eq Surgery.Unknot.greatCircle_eq_unknot_toSphere), fun i => ?_⟩, ?_,
    Manifold3.UnknotSurgery.isSurgeryMap_unknotTwist⟩
  · rw [Subsingleton.elim i 0]
    exact sphereLinkingNumber_corePair_tube (-1)
  · ext i j
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain rfl : j = 0 := Subsingleton.elim j 0
    simp [Link.linkingMatrix, Graph.linkingMatrix, pointGraph]

open Knot.SphereTube in
/-- The same tube and twist do not present the plumbing of the point of weight `1`: the weight is
the linking number of the parallel, not its negative. -/
theorem not_isPlumbingPresentation_pointGraph_one :
    ¬ (pointGraph 1).IsPlumbingPresentation (tube (-1)) (Manifold.sphereOrientation 3)
      Manifold3.UnknotSurgery.unknotTwist := fun h => by
  have e := (sphereLinkingNumber_corePair_tube (-1)).symm.trans (h.1.2 0)
  simp [pointGraph] at e

/-- The determinant of the linking matrix of a presented simply connected manifold is `± 1`: the
first homology is `ℤ^s / M ℤ^s`. -/
theorem Graph.IsPlumbingPresentation.isUnit_det {s : ℕ} {Γ : Graph s} {L : Link (𝓡 3) S3 s}
    {T : Tube L} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [SimplyConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}
    {φ : S3 → M} (h : Γ.IsPlumbingPresentation T o φ) : IsUnit Γ.linkingMatrix.det := by
  obtain ⟨⟨-, hw⟩, hM, hφ⟩ := h
  have hdet := hφ.isUnit_det_linkingMatrix
  rw [funext hw, hM] at hdet
  exact hdet

/-- The plumbing of a point of weight other than `±1` is not the 3-sphere. -/
theorem not_isPlumbingPresentation_pointGraph {m : ℤ} (hm : m ≠ 1) (hm' : m ≠ -1)
    {L : Link (𝓡 3) S3 1} (T : Tube L) (o : Manifold.Orientation (𝓡 3) S3) (φ : S3 → S3) :
    ¬ (pointGraph m).IsPlumbingPresentation T o φ := fun h => by
  have : SimplyConnectedSpace S3 :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have := h.isUnit_det
  simp [Graph.linkingMatrix, pointGraph, Matrix.det_unique, Int.isUnit_iff] at this
  exact this.elim hm hm'

open Knot.SphereTube in
/-- For every two weights some oriented manifold is presented as the plumbing of an edge: the
surgery on the Hopf link. -/
theorem exists_isPlumbingPresentation_edge (a b : ℤ) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M)
      (T : Tube Kirby.complexHopf) (φ : S3 → M),
      (edgeGraph a b).IsPlumbingPresentation T o φ := by
  obtain ⟨T, hT, hf⟩ :=
    Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq Kirby.complexHopf ![a, b]
  obtain ⟨o, hs⟩ := Manifold3.exists_isOrientedDehnSurgery (Manifold.sphereOrientation 3) T hT
    (p := 0) (q := 1) (r := fun _ => -1) (s := fun _ => 0) (fun _ => by simp)
  obtain ⟨φ, hφ⟩ := (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ o).1 hs
  refine ⟨_, inferInstance, inferInstance, inferInstance, o, T, φ,
    ⟨isChainedLink_complexHopf, hf⟩, ?_, hφ⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Link.linkingMatrix, Graph.linkingMatrix, edgeGraph, SimpleGraph.starGraph,
      Kirby.sphereLinkingNumber_complexHopf_of_ne]

open Knot.SphereTube in
/-- Neighbouring components of a presentation link `+1`, not `-1`: the Hopf link with one circle
reversed is still the chained link of an edge, and the surgery on it along parallels with the
weights as linking numbers is not a presentation. -/
theorem exists_not_isPlumbingPresentation_edge (a b : ℤ) :
    ∃ (L : Link (𝓡 3) S3 2) (T : Tube L) (M : Type) (_ : TopologicalSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
      (o : Manifold.Orientation (𝓡 3) M) (φ : S3 → M),
      IsPlumbingLink (edgeGraph a b) T ∧
        Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o φ ∧
        ¬ (edgeGraph a b).IsPlumbingPresentation T o φ := by
  set L := (tube 0).conj.meridianPair 0 with hL
  obtain ⟨T, hT, hf⟩ :=
    Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq L ![a, b]
  obtain ⟨o, hs⟩ := Manifold3.exists_isOrientedDehnSurgery (Manifold.sphereOrientation 3) T hT
    (p := 0) (q := 1) (r := fun _ => -1) (s := fun _ => 0) (fun _ => by simp)
  obtain ⟨φ, hφ⟩ := (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ o).1 hs
  refine ⟨L, T, _, inferInstance, inferInstance, inferInstance, o, φ,
    ⟨isChainedLink_of_isotopic_meridianPair (by simp [edgeGraph, SimpleGraph.starGraph])
      (tube 0).conj 1 (Link.IsotopicB.of_eq rfl), hf⟩, hφ, ?_⟩
  rintro ⟨-, hm, -⟩
  have h := congrFun (congrFun hm 0) 1
  simp [Link.linkingMatrix, Graph.linkingMatrix, edgeGraph, SimpleGraph.starGraph, hL,
    sphereLinkingNumber_meridianPair_conj_tube] at h

/-- The surgery on the left trefoil presents no plumbing of a point: the link of a presentation is
the chained link of unknots. -/
theorem not_isPlumbingPresentation_leftTrefoil (m : ℤ) (T : Tube leftTrefoil.toSphere)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (φ : S3 → M) :
    ¬ (pointGraph m).IsPlumbingPresentation T o φ := fun h =>
  not_isChainedLink_leftTrefoil _ h.1.1

/-- Where the other vertices present the 3-sphere as their plumbed manifold, the component of
`v₀` gives the plumbed knot: both notions read the framed surgery in the same way. -/
theorem isPlumbedKnot_of_isPlumbingPresentation {s : ℕ} {Γ : Graph (s + 1)} {v₀ : Fin (s + 1)}
    {L : Link (𝓡 3) S3 (s + 1)} {T : Tube L} {φ : S3 → S3} {K : Link (𝓡 3) S3 1}
    (hL : IsPlumbingLink Γ T) (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (h : (Γ.deleteVertex v₀).IsPlumbingPresentation
      (T.sublink (Fin.succAboveEmb v₀)) (Manifold.sphereOrientation 3) φ)
    (hK : K.carrier = φ '' (L.component v₀).carrier) : IsPlumbedKnot Γ v₀ K :=
  ⟨L, T, φ, ⟨hL, hT, h.2⟩, hK⟩

/-- A presentation of a plumbed manifold is a plumbing link of the tree, oriented as the tree, with
a surgery along it. -/
theorem Graph.isPlumbingPresentation_iff {s : ℕ} (Γ : Graph s) {L : Link (𝓡 3) S3 s} (T : Tube L)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (φ : S3 → M) :
    Γ.IsPlumbingPresentation T o φ ↔
      IsPlumbingLink Γ T ∧ L.linkingMatrix Γ.weight = Γ.linkingMatrix ∧
        Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o φ :=
  Iff.rfl

/-- The parallel of every component of a presentation has the weight of the vertex as linking
number with the component. -/
theorem Graph.IsPlumbingPresentation.sphereLinkingNumber_corePair {s : ℕ} {Γ : Graph s}
    {L : Link (𝓡 3) S3 s} {T : Tube L} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {φ : S3 → M} (h : Γ.IsPlumbingPresentation T o φ)
    (i : Fin s) : (T.corePair i).sphereLinkingNumber 0 1 = Γ.weight i :=
  h.1.2 i

/-- The first cohomology of a presented manifold is the kernel of the linking matrix of the
weighted tree: values `β` on the meridians are those of a class exactly when `∑ i, M j i • β i = 0`
for all `j`, as `H₁ = ℤ^s / M ℤ^s`. -/
theorem Graph.IsPlumbingPresentation.exists_class_iff {s : ℕ} {Γ : Graph s}
    {L : Link (𝓡 3) S3 s} {T : Tube L} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {φ : S3 → M} (h : Γ.IsPlumbingPresentation T o φ)
    {G : Type} [AddCommGroup G] (β : Fin s → G) :
    (∃ c : AlgebraicTopology.singularCohomologyB ℤ M G 1, ∀ (i : Fin s) (μ : C(Circle, M)),
      (∀ z : Circle, μ z = φ (T i (0, (z : ℂ)))) →
        AlgebraicTopology.singularCohomologyB.evalLoop ℤ G (FundamentalGroup.circleLoop μ) c = β i) ↔
      ∀ j, ∑ i, Γ.linkingMatrix j i • β i = 0 := by
  obtain ⟨⟨-, hw⟩, hM, hφ⟩ := h
  have e : L.linkingMatrix (fun i => (T.corePair i).sphereLinkingNumber 0 1) = Γ.linkingMatrix := by
    rw [funext hw, hM]
  refine ⟨fun ⟨c, hc⟩ j => ?_, fun hβ => ?_⟩
  · have := hφ.sum_linkingMatrix_zsmul_eq_zero c β hc j
    rwa [e] at this
  · exact hφ.exists_class_of_sum_linkingMatrix_eq_zero β fun j => by rw [e]; exact hβ j

/-- A presentation determines the weights. -/
theorem Graph.IsPlumbingPresentation.weight_eq {s : ℕ} {Γ Γ' : Graph s} {L : Link (𝓡 3) S3 s}
    {T : Tube L} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {φ : S3 → M}
    (h : Γ.IsPlumbingPresentation T o φ) (h' : Γ'.IsPlumbingPresentation T o φ) :
    Γ.weight = Γ'.weight :=
  funext fun i => (h.1.2 i).symm.trans (h'.1.2 i)

/-! ### Plumbing links -/

open Knot.SphereTube in
/-- The great circle framed by `-1` is the plumbing link of the point of weight `-1`, and not that
of the point of weight `1`. -/
theorem isPlumbingLink_pointGraph_iff (m : ℤ) :
    IsPlumbingLink (pointGraph m) (tube (-1)) ↔ m = -1 := by
  refine ⟨fun h => ((sphereLinkingNumber_corePair_tube (-1)).symm.trans (h.2 0)).symm, ?_⟩
  rintro rfl
  exact isPlumbingPresentation_pointGraph_neg_one.1

/-- For every two weights some framing of the Hopf link is the plumbing link of the edge. -/
theorem exists_isPlumbingLink_edge (a b : ℤ) :
    ∃ T : Tube Kirby.complexHopf, IsPlumbingLink (edgeGraph a b) T := by
  obtain ⟨T, -, hf⟩ :=
    Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq Kirby.complexHopf ![a, b]
  exact ⟨T, isChainedLink_complexHopf, hf⟩

/-- The framed surgery diagram of the Brieskorn sphere `Σ(2, 3, 7)` of the source's figure. -/
theorem exists_isPlumbingLink_brieskorn :
    ∃ (L : Link (𝓡 3) S3 4) (T : Tube L), IsPlumbingLink ((twoLegStar ![-2] ![-3]).attachChain (starCentre 0 0) ![-7]) T := by
  obtain ⟨L, hL⟩ := exists_isChainedLink_brieskorn
  obtain ⟨T, -, hf⟩ := Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq L
    ((twoLegStar ![-2] ![-3]).attachChain (starCentre 0 0) ![-7]).weight
  exact ⟨L, T, hL, hf⟩

/-- A plumbing link determines the weighted tree. -/
theorem IsPlumbingLink.eq {s : ℕ} {Γ Γ' : Graph s} {L : Link (𝓡 3) S3 s} {T : Tube L}
    (h : IsPlumbingLink Γ T) (h' : IsPlumbingLink Γ' T) : Γ = Γ' := by
  obtain ⟨G, w⟩ := Γ
  obtain ⟨G', w'⟩ := Γ'
  obtain rfl : G = G' := h.1.eq_of_isChainedLink h'.1
  obtain rfl : w = w' := funext fun i => (h.2 i).symm.trans (h'.2 i)
  rfl

/-- No framing makes the trefoil the plumbing link of a point. -/
theorem not_isPlumbingLink_leftTrefoil (m : ℤ) (T : Tube leftTrefoil.toSphere) :
    ¬ IsPlumbingLink (pointGraph m) T := fun h => not_isChainedLink_leftTrefoil _ h.1

/-- No framing makes the unlink with two components the plumbing link of an edge. -/
theorem not_isPlumbingLink_unlink_two (a b : ℤ) (T : Tube (unlink 2).toSphere) :
    ¬ IsPlumbingLink (edgeGraph a b) T := fun h => not_isChainedLink_unlink_two h.1

/-- A triangle has no plumbing link. -/
theorem not_isPlumbingLink_triangle (w : Fin 3 → ℤ) {L : Link (𝓡 3) S3 3} (T : Tube L) :
    ¬ IsPlumbingLink ⟨⊤, w⟩ T := fun h => not_isChainedLink_triangle L h.1

/-! ### The knot in `Σ(2, 3, 7)` -/

/-- A tree with one more leaf is a tree. -/
theorem Graph.isTree_attachChain_one {s : ℕ} {Γ : Graph s} (h : Γ.graph.IsTree) (v : Fin s)
    (w : ℤ) : (Γ.attachChain v ![w]).graph.IsTree := by
  classical
  set G := (Γ.attachChain v ![w]).graph
  let f : Γ.graph →g G := ⟨Fin.castAdd 1, fun hab =>
    (Graph.adj_attachChain_castAdd_castAdd ..).2 hab⟩
  have hv : G.Adj (Fin.castAdd 1 v) (Fin.natAdd s 0) :=
    (Graph.adj_attachChain_castAdd_natAdd ..).2 ⟨rfl, rfl⟩
  have hr : ∀ a, G.Reachable (Fin.castAdd 1 v) a := by
    refine Fin.addCases (fun a => (h.connected.preconnected v a).map f) fun a => ?_
    rw [Fin.fin_one_eq_zero a]
    exact hv.reachable
  have : Nonempty (Fin (s + 1)) := ⟨Fin.last s⟩
  refine SimpleGraph.isTree_iff_connected_and_card.2
    ⟨⟨fun a b => (hr a).symm.trans (hr b)⟩, ?_⟩
  have he : G.edgeSet = insert s(Fin.castAdd 1 v, Fin.natAdd s 0)
      (Sym2.map (Fin.castAdd 1) '' Γ.graph.edgeSet) := by
    refine Set.ext (Sym2.ind fun a b => ?_)
    simp only [SimpleGraph.mem_edgeSet, Set.mem_insert_iff, Set.mem_image]
    refine ⟨fun hab => ?_, ?_⟩
    · induction a using Fin.addCases with
      | left i =>
        induction b using Fin.addCases with
        | left j =>
          exact Or.inr ⟨s(i, j), (Graph.adj_attachChain_castAdd_castAdd ..).1 hab, rfl⟩
        | right j =>
          rw [((Graph.adj_attachChain_castAdd_natAdd ..).1 hab).1, Fin.fin_one_eq_zero j]
          exact Or.inl rfl
      | right i =>
        induction b using Fin.addCases with
        | left j =>
          rw [((Graph.adj_attachChain_castAdd_natAdd ..).1 hab.symm).1, Fin.fin_one_eq_zero i]
          exact Or.inl Sym2.eq_swap
        | right j =>
          rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j] at hab
          exact (G.irrefl hab).elim
    · rintro (e | ⟨e', he', e⟩)
      · rw [← SimpleGraph.mem_edgeSet, e]
        exact hv
      · induction e' using Sym2.ind with
        | _ i j =>
          rw [← SimpleGraph.mem_edgeSet, ← e]
          exact f.map_adj he'
  have hn : s(Fin.castAdd 1 v, Fin.natAdd s 0) ∉
      Sym2.map (Fin.castAdd 1) '' Γ.graph.edgeSet := by
    rintro ⟨e, -, he'⟩
    have := Sym2.mem_map.1 (he' ▸ Sym2.mem_mk_right _ (Fin.natAdd s (0 : Fin 1)))
    obtain ⟨i, -, hi⟩ := this
    exact Graph.castAdd_ne_natAdd i 0 hi
  have hT := (SimpleGraph.isTree_iff_connected_and_card.1 h).2
  rw [he, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem hn (Set.toFinite _),
    Set.ncard_image_of_injective _ (Sym2.map.injective (Fin.castAdd_injective _ _)),
    ← Nat.card_coe_set_eq]
  simp only [Nat.card_fin] at hT ⊢
  omega

/-- A link chained in the order of the numbering with the linking matrix of its graph grows by a
meridian to one for the graph with one more leaf. -/
theorem exists_chained_attach {s : ℕ} {Γ : Graph s} {L : Link (𝓡 3) S3 s}
    (hstep : ∀ i : Fin s, (i.val = 0 → (L.component i).IsotopicB Knot.unknot.toSphere) ∧
      (i.val ≠ 0 → ∃ (T : Tube (L.sublink ((Fin.castLEEmb i.isLt.le).trans
          (1 : Equiv.Perm (Fin s)).toEmbedding))) (j : Fin i.val),
        Γ.graph.Adj (Fin.castLE i.isLt.le j) i ∧
          (L.component i).carrier = (T.meridian j).carrier))
    (hM : L.linkingMatrix Γ.weight = Γ.linkingMatrix) (v : Fin s) (w : ℤ) :
    ∃ L' : Link (𝓡 3) S3 (s + 1),
      (∀ i : Fin (s + 1), (i.val = 0 → (L'.component i).IsotopicB Knot.unknot.toSphere) ∧
        (i.val ≠ 0 → ∃ (T : Tube (L'.sublink ((Fin.castLEEmb i.isLt.le).trans
            (1 : Equiv.Perm (Fin (s + 1))).toEmbedding))) (j : Fin i.val),
          (Γ.attachChain v ![w]).graph.Adj (Fin.castLE i.isLt.le j) i ∧
            (L'.component i).carrier = (T.meridian j).carrier)) ∧
      L'.linkingMatrix (Γ.attachChain v ![w]).weight = (Γ.attachChain v ![w]).linkingMatrix := by
  classical
  obtain ⟨T, hT, -⟩ := Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq L Γ.weight
  have hold : ∀ (i : Fin s) (t : ℝ), addMeridian T v i.castSucc t = L i t :=
    fun i t => congrFun (Fin.snoc_castSucc (α := fun _ => ℝ → S3) (T.meridian v 0) L.toFun i) t
  have hnew : ∀ t : ℝ, addMeridian T v (Fin.last s) t = T.meridian v 0 t :=
    fun t => congrFun (Fin.snoc_last (α := fun _ => ℝ → S3) (T.meridian v 0) L.toFun) t
  have hlk : ∀ a : Fin s, (addMeridian T v).sphereLinkingNumber a.castSucc (Fin.last s) =
      if a = v then 1 else 0 := by
    intro a
    let f : Fin 2 ↪ Fin (s + 1) := ⟨![a.castSucc, Fin.last s], by
      intro x y hxy
      have h1 := (Fin.castSucc_lt_last a).ne
      fin_cases x <;> fin_cases y <;>
        first | rfl | exact absurd hxy h1 | exact absurd hxy.symm h1⟩
    have e : (addMeridian T v).sphereLinkingNumber a.castSucc (Fin.last s) =
        ((addMeridian T v).sublink f).sphereLinkingNumber 0 1 :=
      (Link.sphereLinkingNumber_sublink _ f 0 1).symm
    have e' : (addMeridian T v).sublink f = withMeridian T a v := by
      refine Link.ext fun k t => ?_
      revert k
      exact Fin.forall_fin_two.2 ⟨hold a t, hnew t⟩
    rw [e, e']
    by_cases h : a = v
    · subst h
      rw [if_pos rfl, show withMeridian T a a = T.meridianPair a from Link.ext fun k t => by
        revert k; exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩]
      exact (Knot.Tube.preservesOrientation_sphere_iff_sphereLinkingNumber_meridianPair T).1 hT a
    · rw [if_neg h, sphereLinkingNumber_withMeridian_of_ne T h]
  refine ⟨addMeridian T v, fun i => ?_, ?_⟩
  · induction i using Fin.lastCases with
    | last =>
      refine ⟨fun h0 => absurd v.isLt (by simp only [Fin.val_last] at h0; omega), fun _ => ?_⟩
      have he : L = (addMeridian T v).sublink ((Fin.castLEEmb (Fin.last s).isLt.le).trans
          (1 : Equiv.Perm (Fin (s + 1))).toEmbedding) :=
        Link.ext fun k t => (hold k t).symm
      refine ⟨he ▸ T, v, (Graph.adj_attachChain_castAdd_natAdd (Γ := Γ) (v := v) (k := ![w])
        v 0).2 ⟨rfl, rfl⟩, ?_⟩
      have hm : ∀ {K : Link (𝓡 3) S3 s} (e : L = K),
          ((e ▸ T : Tube K)).meridian v = T.meridian v := by
        rintro K rfl; rfl
      refine Eq.trans ?_ (congrArg Link.carrier (hm he)).symm
      rw [carrier_one, carrier_one]
      exact congrArg Set.range (funext hnew)
    | cast i =>
      have hc : (addMeridian T v).component i.castSucc = L.component i :=
        Link.ext fun _ t => hold i t
      refine ⟨fun h0 => hc ▸ (hstep i).1 h0, fun h0 => ?_⟩
      obtain ⟨U, j, hj, hU⟩ := (hstep i).2 h0
      have he : L.sublink ((Fin.castLEEmb i.isLt.le).trans
            (1 : Equiv.Perm (Fin s)).toEmbedding) =
          (addMeridian T v).sublink ((Fin.castLEEmb i.castSucc.isLt.le).trans
            (1 : Equiv.Perm (Fin (s + 1))).toEmbedding) :=
        Link.ext fun k t => (hold (Fin.castLE i.isLt.le k) t).symm
      refine ⟨he ▸ U, j, (Graph.adj_attachChain_castAdd_castAdd (Γ := Γ) (v := v) (k := ![w])
        (Fin.castLE i.isLt.le j) i).2 hj, ?_⟩
      rw [hc, hU]
      have hm : ∀ {K : Link (𝓡 3) S3 i.val}
          (e : L.sublink ((Fin.castLEEmb i.isLt.le).trans
            (1 : Equiv.Perm (Fin s)).toEmbedding) = K),
          ((e ▸ U : Tube K)).meridian j = U.meridian j := by
        rintro K rfl; rfl
      exact (congrArg Link.carrier (hm he)).symm
  · have hin : ∀ a b : Fin s, (addMeridian T v).sphereLinkingNumber a.castSucc b.castSucc =
        L.sphereLinkingNumber a b := by
      intro a b
      have e : L = (addMeridian T v).sublink Fin.castSuccEmb :=
        Link.ext fun k t => (hold k t).symm
      conv_rhs => rw [e, Link.sphereLinkingNumber_sublink]
      rfl
    ext i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simp [Link.linkingMatrix, Graph.linkingMatrix]
      | cast j =>
        simp only [Link.linkingMatrix, Graph.linkingMatrix, Matrix.of_apply,
          (Fin.castSucc_lt_last j).ne', if_false]
        rw [Link.sphereLinkingNumber_symm, hlk, SimpleGraph.adj_comm]
        exact if_congr ((Graph.adj_attachChain_castAdd_natAdd (Γ := Γ) (v := v) (k := ![w])
          j 0).trans (by simp)).symm rfl rfl
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simp only [Link.linkingMatrix, Graph.linkingMatrix, Matrix.of_apply,
          (Fin.castSucc_lt_last i).ne, if_false]
        rw [hlk]
        exact if_congr ((Graph.adj_attachChain_castAdd_natAdd (Γ := Γ) (v := v) (k := ![w])
          i 0).trans (by simp)).symm rfl rfl
      | cast j =>
        have h1 := congrFun (congrFun hM i) j
        simp only [Link.linkingMatrix, Graph.linkingMatrix, Matrix.of_apply] at h1 ⊢
        simp only [Fin.castSucc_inj, hin]
        by_cases e : i = j
        · subst e
          rw [if_pos rfl, if_pos rfl]
        · rw [if_neg e] at h1 ⊢
          rw [if_neg e, h1, if_neg e]
          exact if_congr (Graph.adj_attachChain_castAdd_castAdd (Γ := Γ) (v := v) (k := ![w])
            i j).symm rfl rfl

/-- The trefoil in the source's Brieskorn sphere: the end of a leg `-7, p` at the centre of
`-1; -2, -3` is a knot in the oriented manifold that the other vertices present, the plumbing of
`-1; -2, -3, -7`, with linking matrix of determinant `1`. -/
theorem exists_isKnotPresentation_brieskorn (p : ℤ) :
    let Δ := (twoLegStar ![-2] ![-3]).attachChain (starCentre 0 0) ![-7]
    let Γ := Δ.attachChain (Fin.last 3) ![p]
    Δ.linkingMatrix.det = 1 ∧
      ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
        (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M)
        (L : Link (𝓡 3) S3 5) (T : Tube L) (φ : S3 → M),
        Γ.IsKnotPresentation (Fin.last 4) T o φ := by
  classical
  intro Δ Γ
  refine ⟨?_, ?_⟩
  · have : Δ.linkingMatrix = !![-1, 1, 1, 1; 1, -2, 0, 0; 1, 0, -3, 0; 1, 0, 0, -7] := by
      ext i j
      simp only [Δ, Graph.linkingMatrix, Matrix.of_apply, twoLegStar, Graph.attachChain,
        SimpleGraph.sup_adj, SimpleGraph.map_adj, SimpleGraph.edge_adj, SimpleGraph.bot_adj,
        SimpleGraph.pathGraph_adj, false_and, false_or, exists_false]
      fin_cases i <;> fin_cases j <;> decide
    rw [this]
    decide
  let Γ₁ : Graph 1 := ⟨⊥, fun _ => -1⟩
  obtain ⟨L₂, h₂, m₂⟩ := exists_chained_attach (Γ := Γ₁) (L := Knot.SphereTube.greatCircle)
    (fun i => ⟨fun _ => Link.IsotopicB.of_eq (by
      rw [← Surgery.Unknot.greatCircle_eq_unknot_toSphere]
      exact Link.ext fun k t => by rw [Subsingleton.elim k 0, Subsingleton.elim i 0]; rfl),
      fun h => absurd (by omega) h⟩)
    (by ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
        simp [Link.linkingMatrix, Graph.linkingMatrix]) 0 (-2)
  obtain ⟨L₃, h₃, m₃⟩ := exists_chained_attach h₂ m₂ (Fin.castAdd 1 0) (-3)
  obtain ⟨L₄, h₄, m₄⟩ := exists_chained_attach h₃ m₃ (starCentre 0 0) (-7)
  obtain ⟨L, hL, mL⟩ := exists_chained_attach h₄ m₄ (Fin.last 3) p
  have ht : Γ.graph.IsTree := by
    refine Graph.isTree_attachChain_one (Graph.isTree_attachChain_one
      (Graph.isTree_attachChain_one (Graph.isTree_attachChain_one ?_ _ _) _ _) _ _) _ _
    exact ⟨⟨fun a b => Subsingleton.elim a b ▸ .rfl⟩, SimpleGraph.isAcyclic_bot⟩
  obtain ⟨T, hT, hf⟩ :=
    Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq L Γ.weight
  obtain ⟨o, hs⟩ := Manifold3.exists_isOrientedDehnSurgery (Manifold.sphereOrientation 3)
    (T.sublink (Fin.succAboveEmb (Fin.last 4))) (fun i => hT _)
    (p := 0) (q := 1) (r := fun _ => -1) (s := fun _ => 0) (fun _ => by simp)
  obtain ⟨φ, hφ⟩ := (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ o).1 hs
  refine ⟨_, inferInstance, inferInstance, inferInstance, o, L, T, φ,
    ⟨⟨ht, L, 1, Link.IsotopicB.refl _, hL⟩, hf⟩, hT, ?_, hφ⟩
  ext i j
  have h := congrFun (congrFun mL (Fin.succAboveEmb (Fin.last 4) i))
    (Fin.succAboveEmb (Fin.last 4) j)
  simp only [Link.linkingMatrix, Graph.linkingMatrix, Matrix.of_apply, Graph.deleteVertex,
    Function.comp_apply, SimpleGraph.comap_adj, Fin.succAboveEmb_apply,
    Link.sphereLinkingNumber_sublink, Fin.succAbove_right_inj] at h ⊢
  exact h

/-! ### The plumbed manifold of a tree and its first homology -/

open AlgebraicTopology in
/-- The first homology of a presented manifold is `ℤ^s / M ℤ^s`, for the linking matrix `M` of the
weighted tree. -/
theorem Graph.IsPlumbingPresentation.homology_equiv {s : ℕ} {Γ : Graph s} {L : Link (𝓡 3) S3 s}
    {T : Tube L} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {φ : S3 → M}
    (h : Γ.IsPlumbingPresentation T o φ) :
    Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of M) ≃ₗ[ℤ] (Fin s → ℤ) ⧸ LinearMap.range Γ.linkingMatrix.mulVecLin) :=
  FurtherNotions.PlumbingWRT.nonempty_homology_linearEquiv h

/-- Every weighted tree is the plumbing graph of a closed oriented 3-manifold. -/
theorem exists_isPlumbingPresentation_of_isTree {s : ℕ} {Γ : Graph s} (hΓ : Γ.graph.IsTree) :
    ∃ (Y : BordismB.ClosedOrientedManifold 3) (L : Link (𝓡 3) S3 s) (T : Tube L)
      (φ : S3 → Y.carrier), Γ.IsPlumbingPresentation T Y.orientation φ :=
  FurtherNotions.PlumbingWRT.exists_isPlumbingPresentation hΓ

open AlgebraicTopology in
/-- The first homology of the plumbed manifold of a point of weight `m` is `ℤ / m`, as it is for a
lens space, and for `S¹ × S²` when `m = 0`. -/
theorem homology_pointGraph {m : ℤ} {L : Link (𝓡 3) S3 1} {T : Tube L} {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {φ : S3 → M}
    (h : (pointGraph m).IsPlumbingPresentation T o φ) :
    Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of M) ≃+ ZMod m.natAbs) := by
  obtain ⟨E⟩ := h.homology_equiv
  let e : (Fin 1 → ℤ) ≃ₗ[ℤ] ℤ := LinearEquiv.funUnique (Fin 1) ℤ ℤ
  have he : (LinearMap.range (pointGraph m).linkingMatrix.mulVecLin).map
      (e : (Fin 1 → ℤ) →ₗ[ℤ] ℤ) = Ideal.span {m} := by
    ext a
    simp only [Submodule.mem_map, LinearMap.mem_range, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x 0, by simp [e, Matrix.mulVec, dotProduct, Graph.linkingMatrix, pointGraph, mul_comm]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨_, ⟨fun _ => t, rfl⟩, by
        simp [e, Matrix.mulVec, dotProduct, Graph.linkingMatrix, pointGraph, mul_comm]⟩
  exact ⟨(E.trans (Submodule.Quotient.equiv _ _ e he)).toAddEquiv.trans
    (Int.quotientSpanEquivZMod m).toAddEquiv⟩

open AlgebraicTopology in
/-- The plumbing graph of the source's figure, that of `Σ(2, 3, 7)`, presents a closed oriented
3-manifold with the first homology of the 3-sphere. -/
theorem exists_isPlumbingPresentation_brieskorn :
    ∃ (Y : BordismB.ClosedOrientedManifold 3) (L : Link (𝓡 3) S3 4) (T : Tube L)
      (φ : S3 → Y.carrier),
      ((twoLegStar ![-2] ![-3]).attachChain (starCentre 0 0) ![-7]).IsPlumbingPresentation T
        Y.orientation φ ∧
      Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of Y.carrier)) := by
  obtain ⟨L₀, hL₀⟩ := exists_isChainedLink_brieskorn
  obtain ⟨Y, L, T, φ, h⟩ := exists_isPlumbingPresentation_of_isTree hL₀.1
  refine ⟨Y, L, T, φ, h, ?_⟩
  obtain ⟨E⟩ := h.homology_equiv
  have hdet := (exists_isKnotPresentation_brieskorn 0).1
  have ht : LinearMap.range ((twoLegStar ![-2] ![-3]).attachChain (starCentre 0 0)
      ![-7]).linkingMatrix.mulVecLin = ⊤ :=
    LinearMap.range_eq_top.2 (Matrix.mulVec_surjective_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det _).2 (hdet ▸ isUnit_one)))
  have := Submodule.Quotient.subsingleton_iff.2 ht
  exact E.toEquiv.subsingleton

end Plumbing

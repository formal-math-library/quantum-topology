/-
The essential system of an action in which a slope with cyclic filling fixes stars.
-/
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Minimal.EssentialSurface
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Minimal.FillingModel
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Lemmas.FundamentalGroup.TorusFreeLoop
import Canon.Lemmas.Manifold3.SlopeCurve
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.TorusSide

/-!
# A slope with cyclic filling that fixes stars is a boundary slope

Let the fundamental group of an irreducible manifold bounded by one torus act on a tree so that
the torus fixes a vertex, the slope `r` fixes the star of every such vertex and every normal
subgroup with cyclic quotient moves every vertex.  If the filling along `r` has cyclic groups,
there is an essential system that meets the torus in curves of slope `r` and is no fibre.

## Main result

* `Manifold3.CyclicSurgery.exists_essentialSystem_of_peripheralAction`
-/

noncomputable section

open Set Metric Topology Function
open scoped Manifold ContDiff unitInterval
open Path.Homotopic.Quotient renaming mk → qmk

namespace Manifold3.CyclicSurgery

/-- A based conjugate of a loop of the source, as a conjugate of an element from the source. -/
private theorem exists_conj_eq_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (ι : C(X, Y)) {o q : X} (γ : Path o q) (P : Path.Homotopic.Quotient (ι o) (ι q)) :
    ∃ D : FundamentalGroup Y (ι o), ∀ l : Path q q,
      FundamentalGroup.fromPath ((P.trans (qmk (l.map ι.continuous))).trans P.symm) =
        D⁻¹ * (FundamentalGroup.map ι o
          (FundamentalGroup.fromPath (qmk ((γ.trans l).trans γ.symm))) * D) := by
  refine ⟨FundamentalGroup.fromPath (P.trans (qmk (γ.map ι.continuous)).symm), fun l => ?_⟩
  show _ = FundamentalGroup.fromPath
    (((P.trans (qmk (γ.map ι.continuous)).symm).trans
        (qmk (((γ.trans l).trans γ.symm).map ι.continuous))).trans
      (P.trans (qmk (γ.map ι.continuous)).symm).symm)
  induction P using Path.Homotopic.Quotient.ind with
  | _ P =>
    set G := γ.map ι.continuous
    have hsymm : ((qmk P).trans (qmk G).symm).symm = (qmk G).trans (qmk P).symm := by
      rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
        ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm, Path.symm_symm,
        Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
    have hcancel : ∀ {a : Y} (Q : Path.Homotopic.Quotient (ι q) a),
        (qmk G).symm.trans ((qmk G).trans Q) = Q := fun Q => by
      rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans]
    rw [hsymm, Path.map_trans, Path.map_trans, ← Path.map_symm]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc, hcancel, G]

/-- Carrying a loop back along a path is conjugating it by the path. -/
private theorem conj_eq_symm {X : Type*} [TopologicalSpace X] {x y : X} (c : Path x y)
    (l : Path y y) : FundamentalGroup.fromPath (qmk ((c.trans l).trans c.symm)) =
      (FundamentalGroup.fundamentalGroupMulEquivOfPath c).symm
        (FundamentalGroup.fromPath (qmk l)) := by
  refine ((FundamentalGroup.fundamentalGroupMulEquivOfPath c).eq_symm_apply).2 ?_
  change qmk (c.symm.trans (((c.trans l).trans c.symm).trans c)) = qmk l
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

/-- The element of a loop through a curve homotopic to the curve of a primitive pair is a
multiple of the pair. -/
private theorem exists_torusEquiv_eq {r : ℤ × ℤ} (hr : IsCoprime r.1 r.2)
    {f : C(Circle, Circle × Circle)} (hf : f.Homotopic ⟨fun u => (u ^ r.1, u ^ r.2), by fun_prop⟩)
    {u₀ : Circle} (γ : Path ((1, 1) : Circle × Circle) (f u₀)) (k : Path u₀ u₀) :
    ∃ n : ℤ, FundamentalGroup.torusEquiv 1 1
        (FundamentalGroup.fromPath (qmk ((γ.trans (k.map f.continuous)).trans γ.symm))) =
      (Multiplicative.ofAdd (n * r.1), Multiplicative.ofAdd (n * r.2)) := by
  let R : C(Circle, Circle × Circle) := ⟨fun u => (u ^ r.1, u ^ r.2), by fun_prop⟩
  let t := FundamentalGroup.torusEquiv (1 : Circle) 1
  let χ : FundamentalGroup (Circle × Circle) (1, 1) →* Multiplicative ℤ :=
    MonoidHom.mk' (fun a => (t a).1 ^ r.2 * (t a).2 ^ (-r.1)) fun a b => by
      simp only [map_mul, Prod.fst_mul, Prod.snd_mul, mul_zpow]
      exact mul_mul_mul_comm _ _ _ _
  have hR : Canon.KillsLoopsThrough χ R := by
    let c : Path ((1, 1) : Circle × Circle) (R 1) := PathConnectedSpace.somePath _ _
    refine Canon.killsLoopsThrough_of_curve χ R c ?_
    have hrep : FundamentalGroup.RepresentsLoop
        ((FundamentalGroup.fundamentalGroupMulEquivOfPath c).symm
          (FundamentalGroup.fromPath (qmk (FundamentalGroup.circleLoop R)))) R :=
      ⟨c, MulEquiv.apply_symm_apply _ _⟩
    rw [Torus.representsLoop_iff_torusEquiv, Torus.loopClass_slopeMap] at hrep
    rw [show FundamentalGroup.fromPath
        (qmk ((c.trans (Canon.circlePath.map R.continuous)).trans c.symm)) =
        (FundamentalGroup.fundamentalGroupMulEquivOfPath c).symm
          (FundamentalGroup.fromPath (qmk (FundamentalGroup.circleLoop R))) from
      (conj_eq_symm c _).trans rfl]
    simp only [χ, MonoidHom.mk'_apply, t, hrep]
    refine Multiplicative.toAdd.injective ?_
    simp
    ring
  have h := (hR.of_homotopic hf) u₀ γ k
  set a := FundamentalGroup.fromPath (qmk ((γ.trans (k.map f.continuous)).trans γ.symm))
  obtain ⟨α, β, hαβ⟩ := hr
  have h' : r.2 * (t a).1.toAdd = r.1 * (t a).2.toAdd := by
    have h2 := congrArg Multiplicative.toAdd h
    simp only [χ, MonoidHom.mk'_apply, toAdd_mul, toAdd_zpow, toAdd_one,
      smul_eq_mul] at h2
    linarith
  refine ⟨α * (t a).1.toAdd + β * (t a).2.toAdd, Prod.ext ?_ ?_⟩ <;>
    refine Multiplicative.toAdd.injective ?_
  · show (t a).1.toAdd = (α * (t a).1.toAdd + β * (t a).2.toAdd) * r.1
    linear_combination (-(t a).1.toAdd) * hαβ + β * h'
  · show (t a).2.toAdd = (α * (t a).1.toAdd + β * (t a).2.toAdd) * r.2
    linear_combination (-(t a).2.toAdd) * hαβ - α * h'

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- **The surface of a slope with cyclic filling that fixes stars.** -/
theorem exists_essentialSystem_of_peripheralAction (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : IsIrreducible M) (T : BoundaryTori M 1) {r : ℤ × ℤ} (hr : IsCoprime r.1 r.2)
    {W₁ : Type} [TopologicalSpace W₁]
    (hW₁ : IsDehnFilling M (fun _ : Unit => range (T.torus 0))
      (fun _ => T.curve 0 r.1 r.2) W₁)
    (x₁ : W₁) [IsCyclic (FundamentalGroup W₁ x₁)] {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (act : FundamentalGroup M (T.torus 0 (1, 1)) →* Equiv.Perm V)
    (hadj : ∀ γ u w, G.Adj u w → G.Adj (act γ u) (act γ w))
    (hinv : ∀ γ u, ¬ G.Adj u (act γ u)) (hfix : ∀ u, ∃ γ, act γ u ≠ u)
    (hvert : ∃ u, ∀ a, act (FundamentalGroup.map ⟨T.torus 0, (T.isEmbedding 0).continuous⟩ (1, 1) a)
      u = u)
    (hstar : ∀ a, FundamentalGroup.torusEquiv 1 1 a =
        (Multiplicative.ofAdd r.1, Multiplicative.ofAdd r.2) →
      ∀ u, (∀ b, act (FundamentalGroup.map ⟨T.torus 0, (T.isEmbedding 0).continuous⟩ (1, 1) b)
          u = u) →
        ∀ w, w = u ∨ G.Adj u w →
          act (FundamentalGroup.map ⟨T.torus 0, (T.isEmbedding 0).continuous⟩ (1, 1) a) w = w)
    (hN : ∀ N : Subgroup (FundamentalGroup M (T.torus 0 (1, 1))), ∀ _ : N.Normal,
      IsCyclic (FundamentalGroup M (T.torus 0 (1, 1)) ⧸ N) → ∀ u, ∃ g ∈ N, act g u ≠ u) :
    ∃ S : Set M, IsEssentialSystem S ∧ ∃ p : S, (p : M) ∈ range (T.torus 0) ∧
      (∀ f : C(Circle, Circle × Circle), Function.Injective f → (∀ z, T.torus 0 (f z) ∈ S) →
        f.Homotopic ⟨fun z => (z ^ r.1, z ^ r.2), by fun_prop⟩ ∨
          f.Homotopic ⟨fun z => (z ^ (-r.1), z ^ (-r.2)), by fun_prop⟩) ∧
      ∀ N : Subgroup (FundamentalGroup M p), ∀ _ : N.Normal,
        IsCyclic (FundamentalGroup M p ⧸ N) →
        ¬ N ≤ (FundamentalGroup.map
          (⟨Subtype.val, continuous_subtype_val⟩ : C(connectedComponentIn S (p : M), M))
          ⟨p, mem_connectedComponentIn p.2⟩).range := by
  have hirr' := hirr.toOther (.ofOther Canon.isTopologicalManifoldWithBoundary_of_chartedSpace)
  have hor := Bridge.isOrientableManifold_of_isOrientableB_halfSpace hM
  let ι : C(Circle × Circle, M) := ⟨T.torus 0, (T.isEmbedding 0).continuous⟩
  let : MulAction (FundamentalGroup M (T.torus 0 (1, 1))) V := MulAction.compHom V act
  obtain ⟨W, _, _, _, _, _, j, ν, ψ, h, hW, hjψ, hψ⟩ := exists_fillingModel T hr hW₁ x₁
  have hmem : ∀ x, x ∈ (𝓡∂ 3).boundary M ↔ ∃ y, T.torus 0 y = x := fun x => by
    rw [← T.iUnion_range, mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ => Subsingleton.elim i 0 ▸ hi, fun hx => ⟨0, hx⟩⟩
  -- loops in the boundary come from the torus
  have hlift : ∀ {q : Circle × Circle} (l : Path (ι q) (ι q)),
      (∀ t, l t ∈ (𝓡∂ 3).boundary M) → ∃ l' : Path q q, l'.map ι.continuous = l := by
    intro q l hl
    choose y hy using fun t => (hmem (l t)).1 (hl t)
    have hyc : Continuous y := (T.isEmbedding 0).continuous_iff.2
      (by simpa [Function.comp_def, hy] using l.continuous)
    exact ⟨⟨⟨y, hyc⟩, (T.isEmbedding 0).injective ((hy 0).trans l.source),
      (T.isEmbedding 0).injective ((hy 1).trans l.target)⟩, Path.ext (funext hy)⟩
  have htube : ∀ l : M, j l ∈ ν '' (univ ×ˢ sphere 0 1) ↔ l ∈ (𝓡∂ 3).boundary M := fun l => by
    rw [h.boundary_eq]
    rfl
  obtain ⟨v₀, hv₀⟩ := hvert
  obtain ⟨S, Z, hS, hZfin, ⟨z₀, hz₀⟩, htrace, hlab⟩ := h.exists_essentialSystem hirr' hor hW hG
    (fun g _ _ hxy => hadj g _ _ hxy) (fun g _ _ hxy hx _ => hinv g _ (by rw [← hx] at hxy; exact hxy))
    hfix (b := T.torus 0 (1, 1)) ((hmem _).2 ⟨_, rfl⟩) (Path.Homotopic.Quotient.refl _)
    (v₀ := v₀) (fun l hl => by
      obtain ⟨l', rfl⟩ := hlift l hl
      refine Eq.trans ?_ (hv₀ (FundamentalGroup.fromPath (qmk l')))
      show act _ v₀ = act _ v₀
      refine congrArg (fun g => act g v₀) ?_
      show FundamentalGroup.fromPath _ = FundamentalGroup.fromPath (qmk (l'.map ι.continuous))
      refine congrArg FundamentalGroup.fromPath ?_
      rw [Path.Homotopic.Quotient.refl_trans, ← Path.Homotopic.Quotient.mk_refl,
        ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm, Path.Homotopic.Quotient.mk_refl,
        Path.Homotopic.Quotient.trans_refl])
    (by
      intro b z m hm P v hv w hw
      obtain ⟨⟨z', c⟩, ⟨hz', hc⟩, hbc⟩ := hm 0
      obtain rfl : z = z' := (eq_of_mem_singleton hz').symm
      obtain ⟨u₀, rfl⟩ : ∃ u : Circle, (u : ℂ) = c := ⟨⟨c, hc⟩, rfl⟩
      obtain rfl : b = ι (ψ (z, u₀)) := h.isEmbedding.injective
        (show j b = j (T.torus 0 (ψ (z, u₀))) by
          rw [hjψ]
          exact (congrArg j m.source).symm.trans hbc.symm)
      obtain ⟨m', rfl⟩ := hlift m fun t => (htube _).1
        (image_mono (Set.prod_mono (subset_univ _) Subset.rfl) (hm t))
      let fz : C(Circle, Circle × Circle) := ⟨fun u => ψ (z, u), by fun_prop⟩
      have hm' : ∀ t, (ψ.symm (m' t)).1 = z := fun t => by
        obtain ⟨⟨z', c'⟩, ⟨hz', hc'⟩, he⟩ := hm t
        have he' := hjψ (ψ.symm (m' t)).1 (ψ.symm (m' t)).2
        rw [Prod.mk.eta, ψ.apply_symm_apply] at he'
        exact (congrArg Prod.fst (h.isOpenEmbedding.injective (he.trans he')).symm).trans hz'
      obtain ⟨k, rfl⟩ : ∃ k : Path u₀ u₀, k.map fz.continuous = m' := by
        refine ⟨⟨⟨fun t => (ψ.symm (m' t)).2, by fun_prop⟩, by simp, by simp⟩,
          Path.ext (funext fun t => ?_)⟩
        show ψ (z, (ψ.symm (m' t)).2) = m' t
        exact (congrArg ψ (show (z, (ψ.symm (m' t)).2) = ψ.symm (m' t) from
          Prod.ext (hm' t).symm rfl)).trans (ψ.apply_symm_apply _)
      let γ : Path ((1, 1) : Circle × Circle) (fz u₀) := PathConnectedSpace.somePath _ _
      obtain ⟨D, hD⟩ := exists_conj_eq_map ι γ P
      obtain ⟨n, hn⟩ := exists_torusEquiv_eq hr (hψ z) γ k
      let a₁ := (FundamentalGroup.torusEquiv (1 : Circle) 1).symm
        (Multiplicative.ofAdd r.1, Multiplicative.ofAdd r.2)
      have ha : FundamentalGroup.fromPath (qmk ((γ.trans (k.map fz.continuous)).trans γ.symm)) =
          a₁ ^ n := (FundamentalGroup.torusEquiv (1 : Circle) 1).injective (by
        rw [hn, map_zpow, MulEquiv.apply_symm_apply]
        refine Prod.ext ?_ ?_ <;> refine Multiplicative.toAdd.injective ?_ <;> simp [mul_comm])
      have hfixv : ∀ a, act (FundamentalGroup.map ι (1, 1) a) (act D v) = act D v := fun a => by
        obtain ⟨η, hη⟩ := Quotient.exists_rep a.toPath
        have hh := hv (((γ.symm.trans η).trans γ).map ι.continuous) fun t =>
          (htube _).2 ((hmem _).2 ⟨_, rfl⟩)
        rw [hD, show FundamentalGroup.fromPath
            (qmk ((γ.trans ((γ.symm.trans η).trans γ)).trans γ.symm)) = a by
          refine Eq.trans ?_ (congrArg FundamentalGroup.fromPath hη)
          refine congrArg FundamentalGroup.fromPath ?_
          change qmk ((γ.trans ((γ.symm.trans η).trans γ)).trans γ.symm) = qmk η
          simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
            Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
            Path.Homotopic.Quotient.trans_refl]
          rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
            Path.Homotopic.Quotient.refl_trans], mul_smul, inv_smul_eq_iff, mul_smul] at hh
        exact hh
      have hw' : a₁ ^ n ∈ (MulAction.stabilizer (FundamentalGroup M (T.torus 0 (1, 1)))
          (act D w)).comap (FundamentalGroup.map ι (1, 1)) :=
        zpow_mem (hstar a₁ (MulEquiv.apply_symm_apply _ _) _ hfixv _
          (hw.imp (congrArg _) (hadj D _ _))) n
      rw [hD, ha, mul_smul, inv_smul_eq_iff, mul_smul]
      exact hw')
  have hS₀ : T.torus 0 (ψ (z₀, 1)) ∈ S := by
    refine (htrace.ge (show j (T.torus 0 (ψ (z₀, 1))) ∈ ν '' (Z ×ˢ sphere 0 1) from ?_)).1
    rw [hjψ]
    exact mem_image_of_mem ν ⟨hz₀, mem_sphere_zero_iff_norm.2 (Circle.norm_coe 1)⟩
  refine ⟨S, hS, ⟨_, hS₀⟩, ⟨_, rfl⟩, fun f hf hfS => ?_, fun N hNn hcyc hle => ?_⟩
  · -- the slope of the curves
    have hfz : ∀ u, (ψ.symm (f u)).1 ∈ Z := fun u => by
      have hu : T.torus 0 (f u) ∈ j ⁻¹' (ν '' (Z ×ˢ sphere 0 1)) :=
        htrace.le ⟨hfS u, (hmem _).2 ⟨_, rfl⟩⟩
      obtain ⟨⟨z', c'⟩, ⟨hz', -⟩, he⟩ := hu
      have he' := hjψ (ψ.symm (f u)).1 (ψ.symm (f u)).2
      rw [Prod.mk.eta, ψ.apply_symm_apply] at he'
      exact congrArg Prod.fst (h.isOpenEmbedding.injective (he.trans he')) ▸ hz'
    obtain ⟨z, hz⟩ : ∃ z, ∀ u, (ψ.symm (f u)).1 = z := by
      refine ⟨(ψ.symm (f 1)).1, fun u => ?_⟩
      have hconn : IsPreconnected (range fun u => (ψ.symm (f u)).1) :=
        isPreconnected_range (by fun_prop)
      by_contra hne
      exact (hconn.infinite_of_nontrivial ⟨_, mem_range_self u, _, mem_range_self 1, hne⟩)
        (hZfin.subset (range_subset_iff.2 hfz))
    let g : C(Circle, Circle) := ⟨fun u => (ψ.symm (f u)).2, by fun_prop⟩
    let fz : C(Circle, Circle × Circle) := ⟨fun u => ψ (z, u), by fun_prop⟩
    have hfg : f = fz.comp g := ContinuousMap.ext fun u => by
      show f u = ψ (z, (ψ.symm (f u)).2)
      rw [← hz u, Prod.mk.eta, ψ.apply_symm_apply]
    have hd := Circle.degree_eq_one_or_neg_one_of_injective g fun u v huv =>
      hf (ψ.symm.injective (Prod.ext ((hz u).trans (hz v).symm) huv))
    obtain ⟨b, a, hab⟩ := Canon.exists_homotopic_torusCurve f
    replace hab : f.Homotopic ⟨fun z => (z ^ a, z ^ b), by fun_prop⟩ := hab
    have hcls := Torus.loopClass_eq_of_homotopic hab
    rw [Torus.loopClass_slopeMap] at hcls
    have h2 : Torus.loopClass f = Torus.loopClass
        ((⟨fun u => (u ^ r.1, u ^ r.2), by fun_prop⟩ : C(Circle, Circle × Circle)).comp g) :=
      Torus.loopClass_eq_of_homotopic (hfg ▸ (hψ z).comp (.refl g))
    have ha : a = r.1 * Circle.degree g := by
      rw [← Circle.degree_zpow r.1, ← Circle.degree_comp]
      exact (congrFun hcls 0).symm.trans (congrFun h2 0)
    have hb : b = r.2 * Circle.degree g := by
      rw [← Circle.degree_zpow r.2, ← Circle.degree_comp]
      exact (congrFun hcls 1).symm.trans (congrFun h2 1)
    rcases hd with hd | hd <;> rw [hd] at ha hb <;> subst a b
    · left
      simpa using hab
    · right
      simpa using hab
  · -- no fibre
    let γ : Path ((1, 1) : Circle × Circle) (ψ (z₀, 1)) := PathConnectedSpace.somePath _ _
    let e := FundamentalGroup.fundamentalGroupMulEquivOfPath (γ.map ι.continuous)
    let χ := (QuotientGroup.mk' N).comp e.toMonoidHom
    have hχ : Surjective χ := (QuotientGroup.mk'_surjective N).comp e.surjective
    obtain ⟨v, hv⟩ := hlab _ hS₀ (qmk (γ.map ι.continuous))
    obtain ⟨g, hg, hgv⟩ := hN χ.ker inferInstance
      (MulEquiv.isCyclic (QuotientGroup.quotientKerEquivOfSurjective χ hχ) |>.2 hcyc) v
    have hgN : e g ∈ N := (QuotientGroup.eq_one_iff _).1 hg
    obtain ⟨l, hl⟩ := hle hgN
    induction l using Path.Homotopic.Quotient.ind with
    | _ η =>
      refine hgv (Eq.trans ?_ (hv (η.map continuous_subtype_val) fun t => (η t).2))
      show act g v = act _ v
      refine congrArg (fun g => act g v) ?_
      rw [← e.symm_apply_apply g, ← hl, ← Path.Homotopic.Quotient.mk_trans,
        ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans, conj_eq_symm]
      rfl

end Manifold3.CyclicSurgery

end

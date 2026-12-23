/-
The boundary of a chain which represents the orientation near the boundary of a bounding
manifold.
-/
import Canon.AlgebraicTopology.RelativeSum
import Canon.Lemmas.Bordism.BoundingRestrict
import Canon.Lemmas.Bordism.FundamentalCycleCollar
import Canon.Lemmas.Duality.CupPairing
import Canon.Lemmas.Duality.CupPairingInvariance
import Canon.Lemmas.Duality.Oriented.ConvexChartTop
import Canon.Lemmas.Duality.SmallCochains
import Canon.Lemmas.Manifold.OrientationAlong
import Canon.Lemmas.Manifold.SignatureExistsUnique

/-!
# The outward convention for boundaries of chains

A cone over an affine simplex of `P`, with its apex at a positive height in `[0, ∞) × P`, has the
simplex as its first face and represents, with the same sign, the orientation opposite to the
product one, that is the one with the outward normal first.  So the boundary of a chain of a
bounding manifold of `P` which represents the orientation at a point of small height over `q`
represents the orientation of `P` at `q`, as far as cocycles supported at `q` see.

## Main results

* `BordismPresentation.SignatureLayer.exists_cone`.
* `BordismB.Bounding.linearCombination_boundary_eq_of_isLocalCycleAt`.
-/

open CategoryTheory Simplicial Opposite Module Set Function AlgebraicTopology Topology
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.SignatureLayer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]

/-- **The cone over the simplex of a local cycle.**  A chain which represents the orientation at
`q` is, relative to the complement of `q`, a multiple of a simplex, which is the first face of a
simplex of `[0, ∞) × P` representing at the height `s` over `q` the orientation opposite to the
product one with the same multiplicity, and whose other faces miss the segment below. -/
theorem exists_cone (o : Manifold.Orientation I P) {q : P} {m : ℕ} (hn : finrank ℝ E = m)
    {y : singularChain P m} (hy : Manifold.IsLocalCycleAt o y q) {s : ℝ} (hs : 0 < s) :
    ∃ (τ : (TopCat.toSSet.obj (TopCat.of P)) _⦋m⦌)
      (σ : (TopCat.toSSet.obj (TopCat.of (EuclideanHalfSpace 1 × P))) _⦋m + 1⦌) (c : ℤ),
      HomologousRel {q}ᶜ (Finsupp.single τ c) y ∧
      Manifold.IsLocalCycleAt (-(BordismB.halfLine.prod o)) (Finsupp.single σ c)
        (Manifold.halfLineMk s, q) ∧
      (∀ r, SingularSimplex.toMap ((TopCat.toSSet.obj
          (TopCat.of (EuclideanHalfSpace 1 × P))).δ 0 σ) r =
        (Manifold.halfLineMk 0, SingularSimplex.toMap τ r)) ∧
      ∀ (i : Fin (m + 2)), i ≠ 0 → ∀ r, SingularSimplex.toMap ((TopCat.toSSet.obj
          (TopCat.of (EuclideanHalfSpace 1 × P))).δ i σ) r ∈
        ({p | Manifold.halfLineCoord p.1 ≤ s ∧ p.2 = q} : Set (EuclideanHalfSpace 1 × P))ᶜ := by
  classical
  obtain ⟨a, b, t₀, τ, w, u, c, hb, hor, ht₀, hp, hτ, hu, hw⟩ := hy
  have hτ1 : ∀ r, SingularSimplex.affine a r ∈ (extChartAt I q).target := fun r => (hτ r).1
  have hτ2 : ∀ r, SingularSimplex.toMap τ r =
      (extChartAt I q).symm (SingularSimplex.affine a r) := fun r => (hτ r).2
  have hp' : SingularSimplex.affine a t₀ = extChartAt I q q := hp
  have hli : LinearIndependent ℝ fun j : Fin m => a j.succ - a 0 := by
    let bE : Basis (Fin (finrank ℝ E)) ℝ E := b
    have h1 := bE.linearIndependent.comp _ (finCongr hn.symm).injective
    have h2 : bE ∘ finCongr hn.symm = fun j : Fin m => a j.succ - a 0 :=
      funext fun j => hb _ j.succ (Fin.val_succ j)
    exact h2 ▸ h1
  have hτq : ∀ r, SingularSimplex.toMap τ r = q → ∀ k, r k = t₀ k := fun r hr k => by
    have h1 := (extChartAt I q).right_inv (hτ1 r)
    rw [← hτ2 r, hr, ← hp'] at h1
    exact (Manifold.eq_of_affine_eq_of_linearIndependent hli h1 k).symm
  -- the cone
  set T : ℝ := 2 * s / t₀.1 0 with hTdef
  have hT : 0 < T := div_pos (by linarith) (ht₀ 0)
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let a' : Fin (m + 2) → EuclideanSpace ℝ (Fin 1) × E :=
    Fin.cons (T • e₀, a 0) fun k => (0, a k)
  let pr : Fin (m + 2) → Fin (m + 1) := Fin.cases 0 id
  have ha' : ∀ r, SingularSimplex.affine a' r =
      ((r 0 * T) • e₀, SingularSimplex.affine a (stdSimplex.map pr r)) := fun r => by
    rw [SingularSimplex.affine_map, SingularSimplex.affine_apply, SingularSimplex.affine_apply,
      Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun k => r k • (a ∘ pr) k)]
    refine Prod.ext ?_ ?_
    · simp [a', Prod.fst_sum, smul_smul]
    · simp [a', pr, Prod.snd_sum]
  have hmap : ∀ r : stdSimplex ℝ (Fin (m + 2)), stdSimplex.map pr r 0 = r 0 + r 1 ∧
      ∀ l : Fin (m + 1), l ≠ 0 → stdSimplex.map pr r l = r l.succ := fun r => by
    refine ⟨?_, fun l hl => ?_⟩
    · rw [stdSimplex_map_apply, Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Finset.sum_eq_zero fun k _ => if_neg (by simp [pr, Fin.succ_ne_zero]), add_zero,
        if_pos (show pr 0 = 0 from rfl), if_pos (show pr (0 : Fin (m + 1)).succ = 0 from rfl)]
      rfl
    · rw [stdSimplex_map_apply, Finset.sum_filter, Fin.sum_univ_succ,
        if_neg (show ¬pr 0 = l from fun h => hl h.symm), zero_add,
        Finset.sum_eq_single l (fun k _ hk => if_neg (show ¬pr k.succ = l from hk))
          (fun h => absurd (Finset.mem_univ l) h), if_pos (show pr l.succ = l from rfl)]
  let σ₀ : C(stdSimplex ℝ (Fin (m + 2)), EuclideanHalfSpace 1 × P) :=
    ⟨fun r => (Manifold.halfLineMk (r 0 * T), SingularSimplex.toMap τ (stdSimplex.map pr r)),
      (Manifold.continuous_halfLineMk.comp (((continuous_apply 0).comp
        continuous_subtype_val).mul continuous_const)).prodMk
        ((SingularSimplex.toMap τ).continuous.comp (stdSimplex.continuous_map _))⟩
  refine ⟨τ, SingularSimplex.ofMap σ₀, c, ⟨w, u, hu, hw⟩, ?_, fun r => ?_, fun i hi r => ?_⟩
  · -- the local class
    set p₀ : EuclideanHalfSpace 1 × P := (Manifold.halfLineMk s, q)
    let t₁f : Fin (m + 2) → ℝ :=
      Fin.cons (t₀.1 0 / 2) fun k => if k = 0 then t₀.1 0 / 2 else t₀.1 k
    have ht₁ : ∀ k, 0 < t₁f k := by
      refine Fin.cases ?_ fun k => ?_
      · exact half_pos (ht₀ 0)
      · simp only [t₁f, Fin.cons_succ]
        split_ifs with hk
        · exact half_pos (ht₀ 0)
        · exact ht₀ k
    have ht₁m : t₁f ∈ stdSimplex ℝ (Fin (m + 2)) := by
      refine ⟨fun k => (ht₁ k).le, ?_⟩
      have h1 := t₀.2.2
      rw [Fin.sum_univ_succ] at h1
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [t₁f, Fin.cons_zero, Fin.cons_succ, if_true, Fin.succ_ne_zero, if_false]
      linarith
    have hpr : stdSimplex.map pr (⟨t₁f, ht₁m⟩ : stdSimplex ℝ (Fin (m + 2))) = t₀ := by
      refine Subtype.ext (funext fun l => ?_)
      rcases eq_or_ne l 0 with rfl | hl
      · refine (hmap _).1.trans ?_
        show t₁f 0 + t₁f ((0 : Fin (m + 1)).succ) = t₀.1 0
        simp only [t₁f, Fin.cons_zero, Fin.cons_succ, if_true]
        ring
      · refine ((hmap _).2 l hl).trans ?_
        show t₁f l.succ = t₀.1 l
        simp only [t₁f, Fin.cons_succ, if_neg hl]
    have hext : ∀ x : EuclideanHalfSpace 1, extChartAt (𝓡∂ 1) (Manifold.halfLineMk s) x = x.1 :=
      fun x => by simp; rfl
    have hmk : ∀ t : ℝ, 0 ≤ t → (Manifold.halfLineMk t).1 = t • e₀ := fun t ht => by
      ext i
      rw [Subsingleton.elim i 0]
      simp [Manifold.halfLineMk, e₀, max_eq_left ht]
    let e₁ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)) :=
      (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)
    let e := e₁.unitsSMul fun _ => -1
    have hev : ∀ i, e i = -e₀ := fun i => by
      simp [e, e₁, e₀, Basis.unitsSMul_apply]
      exact congrArg (fun k => EuclideanSpace.single k (1 : ℝ)) (Subsingleton.elim _ _)
    have heo : e.orientation = -(BordismB.halfLine.toFun (Manifold.halfLineMk s)) := by
      refine (Basis.orientation_unitsSMul e₁ _).trans ?_
      refine Module.Ray.units_smul_of_neg _ ?_ _
      simp
    obtain ⟨b', hb'p, hb'n, hb'0, hb'j⟩ := Orientation.exists_basis_prismFrame e
      (b : Basis _ ℝ E) finrank_euclideanSpace_fin _ hev
      (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 1) × E)) hT (o.toFun q)
    have hprod : ∀ v : Fin (m + 2),
        a' v - a' 0 = if v = 0 then 0 else (-(T • e₀), a (pr v) - a 0) := by
      refine Fin.cases ?_ fun k => ?_
      · simp
      · simp [a', pr, Fin.succ_ne_zero]
    refine ⟨a', b', ⟨t₁f, ht₁m⟩, SingularSimplex.ofMap σ₀, 0, 0, c, fun i k hk => ?_, ?_,
      ht₁, ?_, fun r => ?_, Submodule.zero_mem _, by simp⟩
    · obtain ⟨j, rfl⟩ : ∃ j : Fin (m + 1), j.succ = k :=
        Fin.exists_succ_eq.2 (by rintro rfl; simp at hk)
      refine Eq.trans ?_ (hprod _).symm
      rw [if_neg (Fin.succ_ne_zero j)]
      rw [Fin.val_succ] at hk
      simp only [pr, Fin.cases_succ, id_eq]
      rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
      · obtain rfl : j = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
        exact (hb'0 i hi).trans (by simp)
      · have hi' : (i : ℕ) - 1 < finrank ℝ E := by
          have h1 : (i : ℕ) < finrank ℝ (EuclideanSpace ℝ (Fin 1) × E) := i.2
          have h2 : finrank ℝ (EuclideanSpace ℝ (Fin 1) × E) = 1 + finrank ℝ E := by
            rw [Module.finrank_prod, finrank_euclideanSpace_fin]
          omega
        refine (hb'j i ⟨(i : ℕ) - 1, hi'⟩ (by simp; omega)).trans ?_
        refine (congrArg (fun v => (T • -e₀, v)) (show (b ⟨(i : ℕ) - 1, hi'⟩ : E) = a j - a 0 from
          hb ⟨(i : ℕ) - 1, hi'⟩ j (by simp; omega))).trans ?_
        simp
        rfl
    · have hfin : ∀ x : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 1) × E)
          (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1) × E))),
          Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 1) × E)
            (finCongr (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 1) × E)).finrank_eq)
            (Orientation.map _ (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 1) × E)) x) = x :=
        fun x => by simp
      have ho : (-(BordismB.halfLine.prod o)).toFun p₀ =
          Orientation.prod e.orientation
            (show _root_.Orientation ℝ E (Fin (finrank ℝ E)) from o.toFun q) := by
        rw [heo]
        exact (Orientation.prod_neg_left (E := EuclideanSpace ℝ (Fin 1)) (F := E)
          (show _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 1))
            (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) from
              BordismB.halfLine.toFun (Manifold.halfLineMk s))
          (show _root_.Orientation ℝ E (Fin (finrank ℝ E)) from o.toFun q)).symm
      rw [hfin] at hb'p hb'n
      rcases hor with ⟨h, hc⟩ | ⟨h, hc⟩
      · exact Or.inl ⟨(hb'p h).trans ho.symm, hc⟩
      · exact Or.inr ⟨(hb'n h).trans (congrArg (fun x => -x) ho.symm), hc⟩
    · show SingularSimplex.affine a' ⟨t₁f, ht₁m⟩ = _
      rw [ha', hpr, hp', extChartAt_prod, PartialEquiv.prod_coe]
      refine Prod.ext ?_ rfl
      show (t₁f 0 * T) • e₀ = extChartAt (𝓡∂ 1) (Manifold.halfLineMk s) (Manifold.halfLineMk s)
      rw [hext, hmk s hs.le]
      congr 1
      simp only [t₁f, Fin.cons_zero, T]
      field_simp [(ht₀ 0).ne']
    · show SingularSimplex.affine a' r ∈ _ ∧ SingularSimplex.toMap (SingularSimplex.ofMap σ₀) r =
        (extChartAt ((𝓡∂ 1).prod I) p₀).symm (SingularSimplex.affine a' r)
      have hr0 : 0 ≤ r 0 * T := mul_nonneg (stdSimplex.zero_le r 0) hT.le
      have hin : (r 0 * T) • e₀ ∈ (extChartAt (𝓡∂ 1) (Manifold.halfLineMk s)).target := by
        rw [← hmk _ hr0, ← hext]
        exact (extChartAt _ _).map_source (by simp [chartAt_self_eq])
      rw [ha', extChartAt_prod, PartialEquiv.prod_target, SingularSimplex.toMap_ofMap]
      refine ⟨⟨hin, hτ1 _⟩, ?_⟩
      rw [PartialEquiv.prod_symm, PartialEquiv.prod_coe]
      refine Prod.ext ?_ (hτ2 _)
      show Manifold.halfLineMk (r 0 * T) =
        (extChartAt (𝓡∂ 1) (Manifold.halfLineMk s)).symm ((r 0 * T) • e₀)
      rw [← hmk _ hr0, ← hext, (extChartAt _ _).left_inv (by simp [chartAt_self_eq])]
  · -- the first face
    rw [SingularSimplex.toMap_δ_apply, SingularSimplex.toMap_ofMap]
    have h0 : stdSimplex.map (0 : Fin (m + 2)).succAbove r 0 = 0 :=
      stdSimplex_map_apply_eq_zero _ r 0 fun j => Fin.succAbove_ne 0 j
    have hr : ∀ l : Fin (m + 1), stdSimplex.map (0 : Fin (m + 2)).succAbove r l.succ = r l := by
      intro l
      rw [stdSimplex_map_apply, Finset.sum_filter]
      simp [Fin.succ_inj]
    have h1 : stdSimplex.map pr (stdSimplex.map (0 : Fin (m + 2)).succAbove r) = r := by
      refine Subtype.ext (funext fun l => ?_)
      rcases eq_or_ne l 0 with rfl | hl
      · refine (hmap _).1.trans ?_
        rw [h0, zero_add]
        exact hr 0
      · exact ((hmap _).2 l hl).trans (hr l)
    show (Manifold.halfLineMk (_ * T), SingularSimplex.toMap τ _) = _
    rw [h1, h0, zero_mul]
  · -- the other faces
    rw [SingularSimplex.toMap_δ_apply, SingularSimplex.toMap_ofMap]
    rintro ⟨hle, hq⟩
    set r' := stdSimplex.map i.succAbove r with hr'
    have h0 : r' i = 0 := stdSimplex_map_apply_eq_zero _ r i fun j => Fin.succAbove_ne i j
    have h1 := hτq _ hq
    obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 hi
    rcases eq_or_ne l 0 with rfl | hl
    · have h2 := (h1 0).symm.trans (hmap r').1
      rw [show r' 1 = 0 from h0, add_zero] at h2
      change Manifold.halfLineCoord (Manifold.halfLineMk (r' 0 * T)) ≤ s at hle
      rw [Manifold.halfLineCoord_mk_of_nonneg (mul_nonneg (stdSimplex.zero_le r' 0) hT.le), ← h2,
        hTdef] at hle
      have h3 : t₀.1 0 * (2 * s / t₀.1 0) = 2 * s := by field_simp [(ht₀ 0).ne']
      change t₀.1 0 * (2 * s / t₀.1 0) ≤ s at hle
      rw [h3] at hle
      linarith
    · have h2 := (h1 l).symm.trans ((hmap r').2 l hl)
      exact (ht₀ l).ne' (h2.trans h0)

end BordismPresentation.SignatureLayer

namespace BordismB.Bounding

open BordismPresentation.SignatureLayer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P}

/-- **Outward normal first.**  Let a chain of a bounding manifold of `P` represent the
orientation at the height `s` over `q`, and let its boundary lie below that height.  The
projection of the boundary and a chain which represents the orientation of `P` at `q` take the
same value on every cocycle which vanishes off `q`. -/
theorem linearCombination_boundary_eq_of_isLocalCycleAt (W : Bounding I P o) {m : ℕ}
    (hn : finrank ℝ E = m) {q : P} {ψ : singularCochain P ℝ m}
    (hψ : singularCoboundary ℝ P ℝ m ψ = 0) (hψq : IsVanishingOn ψ {q}ᶜ)
    {y : singularChain P m} (hy : Manifold.IsLocalCycleAt o y q)
    {s : ℝ} (hs : 0 < s) {a : singularChain W.carrier (m + 1)}
    {d : singularChain (EuclideanHalfSpace 1 × P) m}
    (hd : d ∈ singularChainsIn _ {p | Manifold.halfLineCoord p.1 < s} m)
    (ha : singularChainBoundary W.carrier (m + 1) a =
      singularChainPush m ⟨W.collar, W.isOpenEmbedding_collar.continuous⟩ d)
    (hloc : Manifold.IsLocalCycleAt W.orientation a (W.collar (Manifold.halfLineMk s, q))) :
    Finsupp.linearCombination ℤ ψ (singularChainPush m ⟨Prod.snd, continuous_snd⟩ d) =
      Finsupp.linearCombination ℤ ψ y := by
  obtain ⟨τ, σ, c, hτy, hσ, hface, hfaces⟩ := exists_cone o hn hy hs
  let col : C(EuclideanHalfSpace 1 × P, W.carrier) :=
    ⟨W.collar, W.isOpenEmbedding_collar.continuous⟩
  let pr : C(EuclideanHalfSpace 1 × P, P) := ⟨Prod.snd, continuous_snd⟩
  let L : Set (EuclideanHalfSpace 1 × P) := {p | Manifold.halfLineCoord p.1 < s}
  let M : Set (EuclideanHalfSpace 1 × P) := {p | Manifold.halfLineCoord p.1 ≤ s ∧ p.2 = q}
  let p₀ : EuclideanHalfSpace 1 × P := (Manifold.halfLineMk s, q)
  let jA : C(L, W.carrier) := col.restrict L
  have hjA : Function.Injective jA := W.injective_collar.comp Subtype.val_injective
  let A : Set W.carrier := col '' L
  let B : Set W.carrier := (col '' M)ᶜ
  have hA : IsOpen A := W.isOpenEmbedding_collar.isOpenMap _
    (isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const)
  have hB : IsOpen B := by
    refine (IsCompact.isClosed ?_).isOpen_compl
    have hM : M = {t | Manifold.halfLineCoord t ≤ s} ×ˢ {q} := rfl
    exact (hM ▸ (Manifold.isCompact_halfLineCoord_le s).prod isCompact_singleton).image
        col.continuous
  have hcover : ({col p₀}ᶜ : Set W.carrier) ⊆ A ∪ B := by
    intro x hx
    by_contra hxn
    rw [mem_union, not_or] at hxn
    obtain ⟨⟨t, x'⟩, ⟨ht, hx'⟩, rfl⟩ := not_not.1 hxn.2
    obtain rfl : x' = q := hx'
    refine hx ?_
    rcases ht.lt_or_eq with ht | ht
    · exact absurd ⟨_, ht, rfl⟩ hxn.1
    · obtain rfl : t = Manifold.halfLineMk s :=
        Manifold.halfLine_ext (ht.trans (Manifold.halfLineCoord_mk_of_nonneg hs.le).symm)
      rfl
  let Ψ₀ : singularCochain W.carrier ℝ m :=
    singularCochainExtend ℝ ℝ m jA (singularCochainMap ℝ ℝ m (pr.restrict L) ψ)
  have hrjA : range jA = A := by
    rw [show ⇑jA = col ∘ Subtype.val from rfl, range_comp, Subtype.range_coe]
  have hΨA : IsVanishingOn (singularCoboundary ℝ W.carrier ℝ m Ψ₀) A := by
    intro σ' hσ'
    obtain ⟨e, he⟩ := exists_singularChainPush_eq_of_isEmbedding
      (W.isOpenEmbedding_collar.isEmbedding.comp IsEmbedding.subtypeVal : IsEmbedding jA)
      (c := Finsupp.single σ' 1)
      (single_mem_singularChainsIn_of_forall_mem σ' (fun t => hrjA.ge (hσ' t)) 1)
    have h := Finsupp.linearCombination_single ℤ 1 σ' (v := singularCoboundary ℝ W.carrier ℝ m Ψ₀)
    rw [one_smul, ← he, ← linearCombination_singularCochainMap_eq (R := ℝ),
      singularCochainMap_singularCoboundary,
      singularCochainMap_singularCochainExtend (R := ℝ) m jA hjA,
      ← singularCochainMap_singularCoboundary, hψ, map_zero, Finsupp.linearCombination_zero,
      LinearMap.zero_apply] at h
    exact h.symm
  have hΨB : IsVanishingOn Ψ₀ B := by
    intro σ' hσ'
    by_cases h : ∃ τ', (TopCat.toSSet.map (TopCat.ofHom jA)).app (op ⦋m⦌) τ' = σ'
    · obtain ⟨τ', rfl⟩ := h
      rw [show Ψ₀ _ = _ from singularCochainExtend_apply_map m jA hjA _ τ',
        singularCochainMap_apply]
      refine hψq _ fun t => ?_
      have h1 := hσ' t
      change SingularSimplex.toMap (singularSimplexMap m (pr.restrict L) τ') t ≠ q
      change SingularSimplex.toMap (singularSimplexMap m jA τ') t ∈ B at h1
      rw [toMap_singularSimplexMap] at h1 ⊢
      exact fun hq => h1 ⟨_, ⟨le_of_lt (SingularSimplex.toMap τ' t).2, hq⟩, rfl⟩
    · exact singularCochainExtend_apply_of_not_exists m jA _ σ' h
  obtain ⟨Ψ, hΨ, hΨA', hΨB'⟩ := exists_isVanishingOn_coboundary_union hA hB Ψ₀ hΨA
    (hΨB.singularCoboundary ℝ)
  -- both chains represent the orientation at the point
  have hn' : finrank ℝ (EuclideanSpace ℝ (Fin 1) × E) = m + 1 := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, hn, add_comm]
  have hcol : ((𝓡∂ 1).prod I).IsInteriorPoint (col p₀) := by
    refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h => ?_
    have h' := (W.collar_mem_boundary_iff (Manifold.halfLineMk s) q).1 h
    rw [Manifold.halfLineCoord_mk_of_nonneg hs.le] at h'
    exact hs.ne' h'
  have hp₀ : ((𝓡∂ 1).prod I).IsInteriorPoint p₀ :=
    ((W.isLocalDiffeomorph_collar p₀).isInteriorPoint_iff (by simp)).2 hcol
  have hσW : Manifold.IsLocalCycleAt W.orientation
      (singularChainPush (m + 1) col (Finsupp.single σ c)) (col p₀) :=
    hσ.push hn' col hp₀ hcol
      ((W.isLocalDiffeomorph_collar p₀).mdifferentiableAt (by simp))
      (Manifold.Orientation.preservesAt_neg_left_iff.2 (W.reverses_collar p₀))
      (fun p hp => W.injective_collar hp)
  have key := (Manifold.IsLocalCycleAt.homologousRel hn' hcol hloc hσW).linearCombination_eq
    (hΨ.mono hcover) (singularCoboundary_singularCoboundary (R := ℝ) m Ψ)
  rw [linearCombination_singularCoboundary_eq (R := ℝ),
    linearCombination_singularCoboundary_eq (R := ℝ), ha,
    singularChainBoundary_singularChainPush] at key
  have hΨ' : ∀ (T : Set W.carrier) (e : singularChain W.carrier m),
      IsVanishingOn (Ψ - Ψ₀) T → e ∈ singularChainsIn W.carrier T m →
        Finsupp.linearCombination ℤ Ψ e = Finsupp.linearCombination ℤ Ψ₀ e := fun T e hT he => by
    rw [← sub_eq_zero, ← linearCombination_sub_cochain, hT.linearCombination_eq_zero he]
  have hval : ∀ e ∈ singularChainsIn (EuclideanHalfSpace 1 × P) L m,
      Finsupp.linearCombination ℤ Ψ (singularChainPush m col e) =
        Finsupp.linearCombination ℤ ψ (singularChainPush m pr e) := by
    intro e he
    rw [hΨ' A _ hΨA' (singularChainPush_mem_singularChainsIn m col (mapsTo_image col L) he)]
    obtain ⟨e', rfl⟩ := he
    erw [← singularChainPush_comp, ← singularChainPush_comp,
      show col.comp ((ContinuousMap.id _).restrict L) = jA from rfl,
      show pr.comp ((ContinuousMap.id _).restrict L) = pr.restrict L from rfl,
      ← linearCombination_singularCochainMap_eq (R := ℝ),
      ← linearCombination_singularCochainMap_eq (R := ℝ),
      singularCochainMap_singularCochainExtend (R := ℝ) m jA hjA]
  refine (hval d hd).symm.trans (key.trans ?_)
  rw [singularChainBoundary_single_succ, map_sum, map_sum, Fin.sum_univ_succ,
    Finset.sum_eq_zero, add_zero]
  · have hδ : singularSimplexMap m pr
        ((TopCat.toSSet.obj (TopCat.of (EuclideanHalfSpace 1 × P))).δ 0 σ) = τ :=
      SingularSimplex.ext_toMap fun r => by
        rw [toMap_singularSimplexMap]
        show ((SingularSimplex.toMap ((TopCat.toSSet.obj
          (TopCat.of (EuclideanHalfSpace 1 × P))).δ 0 σ) r : EuclideanHalfSpace 1 × P)).2 = _
        rw [hface]
    rw [Fin.val_zero, pow_zero, one_smul]
    refine (hval _ (single_mem_singularChainsIn_of_forall_mem _
      (fun r => by
        rw [hface]
        show Manifold.halfLineCoord (Manifold.halfLineMk 0) < s
        rwa [Manifold.halfLineCoord_mk_of_nonneg le_rfl]) c)).trans ?_
    rw [singularChainPush_single, hδ]
    exact hτy.linearCombination_eq hψq hψ
  · intro i _
    rw [map_smul, map_smul]
    have hm : singularChainPush m col (Finsupp.single
        ((TopCat.toSSet.obj (TopCat.of (EuclideanHalfSpace 1 × P))).δ i.succ σ) c) ∈
        singularChainsIn W.carrier B m :=
      singularChainPush_mem_singularChainsIn m col (S := Mᶜ) (T := B)
        (fun p hp hp' => hp (W.injective_collar.mem_set_image.1 hp'))
        (single_mem_singularChainsIn_of_forall_mem _ (hfaces i.succ (Fin.succ_ne_zero i)) c)
    refine (congrArg _ ((hΨ' B _ hΨB' hm).trans (hΨB.linearCombination_eq_zero hm))).trans ?_
    exact smul_zero _

end BordismB.Bounding

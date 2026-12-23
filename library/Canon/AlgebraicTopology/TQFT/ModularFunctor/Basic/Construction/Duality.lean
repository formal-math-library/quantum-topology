import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Axioms

noncomputable section
open CategoryTheory Geometry Geometry.SimplicialComplex Set Topology TensorProduct
open ExtendedSurface ModularFunctor.LabelSet

namespace DijkgraafWitten

namespace Duality

variable {n : ℕ} [NeZero n]

section Avg
variable (hB : BunFinite (ZMod n))
include hB

lemma avg_add (Y : ExtendedSurface) (F G : Coc (ZMod n) Y.carrier → ℂ) :
    avg n Y (F + G) = avg n Y F + avg n Y G := by
  have := (hB Y).1
  simp only [avg, avgP, Pi.add_apply]
  rw [finsum_add_distrib (Set.toFinite _) (Set.toFinite _), mul_add]

lemma avg_smul (Y : ExtendedSurface) (c : ℂ) (F : Coc (ZMod n) Y.carrier → ℂ) :
    avg n Y (c • F) = c * avg n Y F := by
  have := (hB Y).1
  simp only [avg, avgP, Pi.smul_apply, smul_eq_mul]
  rw [← mul_finsum]
  ring

/-- the normalised sum as a linear form -/
def avgL (Y : ExtendedSurface) : (Coc (ZMod n) Y.carrier → ℂ) →ₗ[ℂ] ℂ where
  toFun := avg n Y
  map_add' := avg_add hB Y
  map_smul' := avg_smul hB Y

lemma avgL_apply (Y : ExtendedSurface) (F : Coc (ZMod n) Y.carrier → ℂ) :
    avgL hB Y F = avg n Y F := rfl

/-- ⟨φ, ψ⟩ = avg (φ ψ) -/
def pair (Y : LES n) : Vsp n Y →ₗ[ℂ] Vsp n Y.reverse →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun φ ψ => avg n Y.toExtendedSurface (fun ρ => φ.1 ρ * ψ.1 ρ))
    (fun a b c => by
      rw [← avg_add hB]; congr 1; funext ρ; exact add_mul (a.1 ρ) (b.1 ρ) _)
    (fun r a b => by
      rw [smul_eq_mul, ← avg_smul hB]; congr 1; funext ρ; exact mul_assoc r (a.1 ρ) _)
    (fun a b c => by
      rw [← avg_add hB]; congr 1; funext ρ; exact mul_add (a.1 ρ) _ _)
    (fun r a b => by
      rw [smul_eq_mul, ← avg_smul hB]; congr 1; funext ρ; exact mul_left_comm (a.1 ρ) r _)

lemma pair_apply (Y : LES n) (φ : Vsp n Y) (ψ : Vsp n Y.reverse) :
    pair hB Y φ ψ = avg n Y.toExtendedSurface (fun ρ => φ.1 ρ * ψ.1 ρ) := rfl

end Avg

lemma wt_eq_one (Y : LES n) (g : Y.toExtendedSurface.carrier → ZMod n)
    (hg : ∀ i, g (bp Y.toExtendedSurface i) = 0) : wt n Y g = 1 := by
  simp only [wt, hg, chi_zero, finprod_one]

lemma bp_reverse (Y : ExtendedSurface) (i : Y.boundaryIndex) : bp Y.reverse i = bp Y i := by
  show Y.param i (stdPLCircle.reflect (vtx 0)) = Y.param i (vtx 0)
  rw [reflect_vtx0]

lemma gInv_mul {Y : LES n} {φ : Coc (ZMod n) Y.toExtendedSurface.carrier → ℂ}
    {ψ : Coc (ZMod n) Y.reverse.toExtendedSurface.carrier → ℂ} (hφ : φ ∈ Vsp n Y)
    (hψ : ψ ∈ Vsp n Y.reverse) : GInv n Y.toExtendedSurface (fun ρ => φ ρ * ψ ρ) := by
  intro ρ g hg
  have e1 := hφ.equiv ρ g
  have e2 := hψ.equiv ρ g
  rw [wt_eq_one Y g hg] at e1
  rw [wt_eq_one Y.reverse g (fun i => by
    rw [show bp Y.reverse.toExtendedSurface i = bp Y.toExtendedSurface i from
      bp_reverse Y.toExtendedSurface i]; exact hg i)] at e2
  show φ (ρ + cob g) * ψ (ρ + cob g) = φ ρ * ψ ρ
  rw [e1, one_mul]
  exact congrArg (φ ρ * ·) (e2.trans (one_mul _))

section Bij
variable (hB : BunFinite (ZMod n)) (hc : ConjMem n) (hp : AvgPos n)
include hB hc hp

lemma pair_injective (Y : LES n) : Function.Injective (pair hB Y) := by
  refine (injective_iff_map_eq_zero _).2 fun φ hφ => ?_
  have hmem := (hc Y φ.1).1 φ.2
  have h0 : pair hB Y φ ⟨_, hmem⟩ = 0 := by rw [hφ]; rfl
  rw [pair_apply] at h0
  refine Subtype.ext (hp Y φ.1 φ.2 ?_)
  rw [← h0]; congr 1; funext ρ; exact mul_comm _ _

lemma pair_flip_injective (hr : AvgRev n) (Y : LES n) :
    Function.Injective (pair hB Y).flip := by
  refine (injective_iff_map_eq_zero _).2 fun ψ hψ => ?_
  have hmem : (fun ρ => (starRingEnd ℂ) (ψ.1 ρ)) ∈ Vsp n Y := by
    refine (hc Y _).2 ?_
    simp only [Complex.conj_conj]
    exact ψ.2
  have h0 : pair hB Y ⟨_, hmem⟩ ψ = 0 := by rw [← LinearMap.flip_apply, hψ]; rfl
  rw [pair_apply] at h0
  refine Subtype.ext (hp Y.reverse ψ.1 ψ.2 ?_)
  exact (hr Y.toExtendedSurface _).trans h0

lemma pair_bijective (hr : AvgRev n) (h3 : VspFinite n) (Y : LES n) :
    Function.Bijective (pair hB Y) := by
  have := h3 Y; have := h3 Y.reverse
  have i₁ := pair_injective hB hc hp Y
  have i₂ := pair_flip_injective hB hc hp hr Y
  have h₁ := LinearMap.finrank_le_finrank_of_injective i₁
  have h₂ := LinearMap.finrank_le_finrank_of_injective i₂
  have d₁ : Module.finrank ℂ (Vsp n Y.reverse →ₗ[ℂ] ℂ) = Module.finrank ℂ (Vsp n Y.reverse) :=
    Subspace.dual_finrank_eq
  have d₂ : Module.finrank ℂ (Vsp n Y →ₗ[ℂ] ℂ) = Module.finrank ℂ (Vsp n Y) :=
    Subspace.dual_finrank_eq
  refine ⟨i₁, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 i₁⟩
  omega

end Bij

omit [NeZero n] in
lemma res_eq_self {X : Type} [TopologicalSpace X] (h : X ≃ₜ X) (hid : ∀ z, h z = z)
    (F : Coc (ZMod n) X → ℂ) : res (homC h) F = F := by
  have : homC h = ContinuousMap.id X := ContinuousMap.ext hid
  rw [this]; rfl

section Laws
variable (n) (h1 : MapMem n) (h2 : IsoInv n) (h3 : VspFinite n) (hB : BunFinite (ZMod n))

lemma pair_reverse (hr : AvgRev n) (Y : LES n) (r : Y.reverse.reverse.Hom Y)
    (h : Homeo Y.reverse.reverse.toExtendedSurface Y.toExtendedSurface)
    (hh : (Quot.mk _ h : MappingClass _ _) = r.toExtendedMorphism.mappingClass)
    (hid : ∀ z, h.toHomeomorph z = z) (x : Vsp n Y) (y : Vsp n Y.reverse) :
    pair hB Y x y = pair hB Y.reverse y (((PreFunctor.preMF n h1 h2 h3).map r).symm x) := by
  set x' : Vsp n Y.reverse.reverse := ((PreFunctor.preMF n h1 h2 h3).map r).symm x
  have hx : x.1 = x'.1 := by
    have e := PreFunctor.map_coe n h1 h2 h3 r x' h hh
    have hres : res (homC h.toHomeomorph) x'.1 = x'.1 := res_eq_self h.toHomeomorph hid x'.1
    refine Eq.trans ?_ (e.trans hres)
    exact congrArg (fun z : Vsp n Y => z.1)
      (((PreFunctor.preMF n h1 h2 h3).map r).apply_symm_apply x).symm
  rw [pair_apply, pair_apply]
  refine Eq.trans ?_ (hr Y.toExtendedSurface _).symm
  congr 1; funext ρ
  rw [hx]
  exact mul_comm _ _

lemma pair_map (hM : AvgMap n) {Y₁ Y₂ : LES n} (f : Y₁.Hom Y₂)
    (f' : Y₁.reverse.Hom Y₂.reverse) (h : Homeo Y₁.toExtendedSurface Y₂.toExtendedSurface)
    (h' : Homeo Y₁.reverse.toExtendedSurface Y₂.reverse.toExtendedSurface)
    (hh : (Quot.mk _ h : MappingClass _ _) = f.toExtendedMorphism.mappingClass)
    (hh' : (Quot.mk _ h' : MappingClass _ _) = f'.toExtendedMorphism.mappingClass)
    (hpt : ∀ z, h.toHomeomorph z = h'.toHomeomorph z) (x : Vsp n Y₁) (y : Vsp n Y₁.reverse) :
    pair hB Y₂ ((PreFunctor.preMF n h1 h2 h3).map f x) ((PreFunctor.preMF n h1 h2 h3).map f' y) =
      pair hB Y₁ x y := by
  have e1 := PreFunctor.map_coe n h1 h2 h3 f x h hh
  have e2 := PreFunctor.map_coe n h1 h2 h3 f' y h' hh'
  set a : Vsp n Y₂ := (PreFunctor.preMF n h1 h2 h3).map f x
  set b : Vsp n Y₂.reverse := (PreFunctor.preMF n h1 h2 h3).map f' y
  rw [pair_apply, pair_apply, show a.1 = _ from e1, show b.1 = _ from e2]
  have hk : (homC h'.toHomeomorph :
      C(Y₁.toExtendedSurface.carrier, Y₂.toExtendedSurface.carrier)) = homC h.toHomeomorph :=
    ContinuousMap.ext fun z => (hpt z).symm
  refine Eq.trans ?_ (hM _ _ h.toHomeomorph h.map_param _ (gInv_mul x.2 y.2))
  congr 1; funext ρ
  exact congrArg (fun k : C(Y₁.toExtendedSurface.carrier, Y₂.toExtendedSurface.carrier) =>
    x.1 (pull (homC h.toHomeomorph) ρ) * y.1 (pull k ρ)) hk

lemma pair_du (hm : DuMem n) (hD : AvgDu n) {Y₁ Y₂ Z : LES n}
    (e : Z.toExtendedSurface.carrier ≃ₜ
      Y₁.toExtendedSurface.carrier ⊕ Y₂.toExtendedSurface.carrier)
    (he : Y₁.IsDisjointUnionVia Y₂ Z e)
    (he' : Y₁.reverse.IsDisjointUnionVia Y₂.reverse Z.reverse e)
    (α₁ : Vsp n Y₁) (α₂ : Vsp n Y₂) (β₁ : Vsp n Y₁.reverse) (β₂ : Vsp n Y₂.reverse) :
    pair hB Z (duBack hm e he (α₁ ⊗ₜ α₂))
        (duBack hm (Y₁ := Y₁.reverse) (Y₂ := Y₂.reverse) (Z := Z.reverse) e he' (β₁ ⊗ₜ β₂)) =
      pair hB Y₁ α₁ β₁ * pair hB Y₂ α₂ β₂ := by
  rw [pair_apply, pair_apply, pair_apply]
  refine Eq.trans ?_ (hD Y₁ Y₂ Z e he _ _ (gInv_mul α₁.2 β₁.2) (gInv_mul α₂.2 β₂.2))
  congr 1; funext ρ
  show α₁.1 (pull (inlC e) ρ) * α₂.1 (pull (inrC e) ρ) *
      (β₁.1 (pull (inlC e) ρ) * β₂.1 (pull (inrC e) ρ)) =
    α₁.1 (pull (inlC e) ρ) * β₁.1 (pull (inlC e) ρ) *
      (α₂.1 (pull (inrC e) ρ) * β₂.1 (pull (inrC e) ρ))
  ring

end Laws

lemma finite_labelings (hs : SurfTop) (Y : ExtendedSurface) (τ : Equiv.Perm Y.boundaryIndex)
    (Z : LES n) (e : Z.toExtendedSurface.carrier ≃ₜ Y.GluedSpace τ) :
    Finite (Y.GluingLabelings τ Z e) := by
  have := (hs Y).2.2.2.1
  unfold ExtendedSurface.GluingLabelings
  infer_instance

/-- The labeling `(l̂, x̂, x)` of `-Y` matching `(l, x, x̂)` of `Y`. A hand copy of the body of
`GluingLabelings.reverse` of `Basic`, kept here because this module does not import `Basic`.
The assembly of the duality axiom in `Basic` relies on the two being definitionally equal,
so any drift between them fails elaboration there rather than going unnoticed. -/
def dualLabeling {L : Type} [ModularFunctor.LabelSet L] {Y : ExtendedSurface}
    {τ : Equiv.Perm Y.boundaryIndex} {Z : LabeledExtendedSurface L} {e : _ ≃ₜ Y.GluedSpace τ}
    (m : Y.GluingLabelings τ Z e) :
    Y.reverse.GluingLabelings τ Z.reverse (e.trans (Y.gluedSpaceReverse τ)) :=
  ⟨fun i => dual (m.1 i), fun i hi => congrArg dual (m.2.1 i hi),
    fun j i hi ht => congrArg dual (m.2.2 j i hi fun t => by
      have h := ht (stdPLCircle.reflect t)
      change Y.gluedSpaceReverse τ (e (Z.toExtendedSurface.param j
          (stdPLCircle.reflect (stdPLCircle.reflect t)))) = Y.gluedSpaceReverse τ
        (Y.gluingMap τ (Y.param i (stdPLCircle.reflect (stdPLCircle.reflect t)))) at h
      rw [stdPLCircle.reflect_reflect] at h
      exact (Y.gluedSpaceReverse τ).injective h)⟩

omit [NeZero n] in
/-- the labelings of `-Y` are the duals of those of `Y` -/
def revEquiv {Y : ExtendedSurface} {τ : Equiv.Perm Y.boundaryIndex} {Z : LES n}
    {e : Z.toExtendedSurface.carrier ≃ₜ Y.GluedSpace τ} :
    Y.GluingLabelings τ Z e ≃
      Y.reverse.GluingLabelings τ Z.reverse (e.trans (Y.gluedSpaceReverse τ)) where
  toFun m := (dualLabeling m)
  invFun m := ⟨fun i => dual (m.1 i), fun i hi => congrArg dual (m.2.1 i hi),
    fun j i hi ht => by
      have h := m.2.2 j i hi fun t =>
        congrArg (Y.gluedSpaceReverse τ) (ht (stdPLCircle.reflect t))
      show dual (m.1 i) = Z.label j
      rw [h]; exact dual_dual _⟩
  left_inv m := Subtype.ext (funext fun i => dual_dual (m.1 i))
  right_inv m := Subtype.ext (funext fun i => dual_dual (m.1 i))

open scoped Classical in
lemma glueBack_val (hm : GlueMem n) {Y : ExtendedSurface} {τ : Equiv.Perm Y.boundaryIndex}
    {Z : LES n} (e : Z.toExtendedSurface.carrier ≃ₜ Y.GluedSpace τ)
    (he : Y.IsGluingVia τ Z.toExtendedSurface e) [Fintype (Y.GluingLabelings τ Z e)]
    (x : DirectSum (Y.GluingLabelings τ Z e) fun m => Vsp n ⟨Y, m.1⟩) :
    (glueBack hm e he x).1 = ∑ m, res (qmap Y τ Z.toExtendedSurface e) (x m).1 := by
  conv_lhs => rw [← DirectSum.sum_univ_of x]
  rw [map_sum, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h := DirectSum.toModule_lof ℂ (ι := Y.GluingLabelings τ Z e)
    (M := fun m => Vsp n ⟨Y, m.1⟩) (N := Vsp n Z)
    (φ := fun m => (res (qmap Y τ Z.toExtendedSurface e)).restrict (hm Y τ Z e he m)) m (x m)
  rw [← DirectSum.lof_eq_of ℂ]
  show ((DirectSum.toModule ℂ _ (Vsp n Z) fun m =>
    (res (qmap Y τ Z.toExtendedSurface e)).restrict (hm Y τ Z e he m))
      (DirectSum.lof ℂ _ (fun m => Vsp n ⟨Y, m.1⟩) m (x m))).1 = _
  rw [h]
  exact LinearMap.coe_restrict_apply _ _

lemma glueBack_val_apply (hm : GlueMem n) {Y : ExtendedSurface}
    {τ : Equiv.Perm Y.boundaryIndex} {Z : LES n}
    (e : Z.toExtendedSurface.carrier ≃ₜ Y.GluedSpace τ)
    (he : Y.IsGluingVia τ Z.toExtendedSurface e) [Fintype (Y.GluingLabelings τ Z e)]
    (x : DirectSum (Y.GluingLabelings τ Z e) fun m => Vsp n ⟨Y, m.1⟩)
    (ρ : Coc (ZMod n) Z.toExtendedSurface.carrier) :
    (glueBack hm e he x).1 ρ = ∑ m, (x m).1 (pull (qmap Y τ Z.toExtendedSurface e) ρ) := by
  rw [glueBack_val, Finset.sum_apply]
  rfl

lemma avg_sum (hB : BunFinite (ZMod n)) (Y : ExtendedSurface) {ι : Type} (s : Finset ι)
    (F : ι → Coc (ZMod n) Y.carrier → ℂ) :
    avg n Y (fun ρ => ∑ i ∈ s, F i ρ) = ∑ i ∈ s, avg n Y (F i) := by
  have h : (fun ρ => ∑ i ∈ s, F i ρ) = ∑ i ∈ s, F i := by
    funext ρ; rw [Finset.sum_apply]
  rw [h]
  exact map_sum (avgL hB Y) F s

lemma vsp_congr {X : ExtendedSurface} {l l' : X.boundaryIndex → Lab n} (h : l = l')
    (φ : Coc (ZMod n) X.carrier → ℂ) (hφ : φ ∈ Vsp n ⟨X, l⟩) : φ ∈ Vsp n ⟨X, l'⟩ := by
  subst h; exact hφ

open scoped Classical in
lemma pair_glue_term (hG : PairGlue n) {Y : ExtendedSurface} {τ : Equiv.Perm Y.boundaryIndex}
    {Z : LES n} (e : Z.toExtendedSurface.carrier ≃ₜ Y.GluedSpace τ)
    (he : Y.IsGluingVia τ Z.toExtendedSurface e)
    (C : Set Y.boundaryIndex) (hC1 : ∀ i, τ i ≠ i → (i ∈ C ↔ τ i ∉ C))
    (hC2 : ∀ i ∈ C, τ i ≠ i) (m : Y.GluingLabelings τ Z e) (α : Vsp n ⟨Y, m.1⟩)
    (m' : Y.reverse.GluingLabelings τ Z.reverse (e.trans (Y.gluedSpaceReverse τ)))
    (β : Vsp n ⟨Y.reverse, m'.1⟩) :
    avg n Z.toExtendedSurface (fun ρ => α.1 (pull (qmap Y τ Z.toExtendedSurface e) ρ) *
        β.1 (pull (qmap Y τ Z.toExtendedSurface e) ρ)) =
      if (dualLabeling m) = m' then ((n : ℂ)⁻¹) ^ Nat.card C * avg n Y (fun ρ => α.1 ρ * β.1 ρ)
        else 0 := by
  have hb : β.1 ∈ Vsp n (⟨Y, (revEquiv.symm m').1⟩ : LES n).reverse :=
    vsp_congr (X := Y.reverse) (funext fun i => (dual_dual (m'.1 i)).symm) _ β.2
  have key := hG Y τ Z e he C hC1 hC2 m (revEquiv.symm m') α.1 α.2 β.1 hb
  refine key.trans (if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl)
  · rw [h]; exact revEquiv.apply_symm_apply m'
  · rw [← h]; exact (revEquiv.symm_apply_apply m).symm

lemma avg_glue_left (hB : BunFinite (ZMod n)) (hs : SurfTop) (hm : GlueMem n)
    {Y : ExtendedSurface} {τ : Equiv.Perm Y.boundaryIndex} {Z : LES n}
    (e : Z.toExtendedSurface.carrier ≃ₜ Y.GluedSpace τ)
    (he : Y.IsGluingVia τ Z.toExtendedSurface e)
    (a : DirectSum (Y.GluingLabelings τ Z e) fun m => Vsp n ⟨Y, m.1⟩)
    (F : Coc (ZMod n) Z.toExtendedSurface.carrier → ℂ) :
    avg n Z.toExtendedSurface (fun ρ => (glueBack hm e he a).1 ρ * F ρ) =
      ∑ᶠ m, avg n Z.toExtendedSurface
        (fun ρ => (a m).1 (pull (qmap Y τ Z.toExtendedSurface e) ρ) * F ρ) := by
  have := finite_labelings hs Y τ Z e
  obtain ⟨_⟩ := nonempty_fintype (Y.GluingLabelings τ Z e)
  rw [finsum_eq_sum_of_fintype]
  have ga := glueBack_val hm e he a
  have h : (fun ρ => (glueBack hm e he a).1 ρ * F ρ) =
      ∑ m, fun ρ => (a m).1 (pull (qmap Y τ Z.toExtendedSurface e) ρ) * F ρ := by
    funext ρ
    refine (congrArg (fun G : Coc (ZMod n) Z.toExtendedSurface.carrier → ℂ => G ρ * F ρ)
      ga).trans ?_
    simp only [Finset.sum_apply, Finset.sum_mul, res_apply]
  exact (congrArg (avgL hB Z.toExtendedSurface) h).trans (map_sum _ _ _)

open scoped Classical in
lemma avg_glue_right (hB : BunFinite (ZMod n)) (hs : SurfTop) (hG : PairGlue n)
    (hm : GlueMem n) {Y : ExtendedSurface} {τ : Equiv.Perm Y.boundaryIndex} {Z : LES n}
    (e : Z.toExtendedSurface.carrier ≃ₜ Y.GluedSpace τ)
    (he : Y.IsGluingVia τ Z.toExtendedSurface e)
    (he' : Y.reverse.IsGluingVia τ Z.reverse.toExtendedSurface
      (e.trans (Y.gluedSpaceReverse τ)))
    (C : Set Y.boundaryIndex) (hC1 : ∀ i, τ i ≠ i → (i ∈ C ↔ τ i ∉ C))
    (hC2 : ∀ i ∈ C, τ i ≠ i) (m : Y.GluingLabelings τ Z e) (α : Vsp n ⟨Y, m.1⟩)
    (b : DirectSum (Y.reverse.GluingLabelings τ Z.reverse (e.trans (Y.gluedSpaceReverse τ)))
      fun m => Vsp n ⟨Y.reverse, m.1⟩) :
    avg n Z.toExtendedSurface (fun ρ => α.1 (pull (qmap Y τ Z.toExtendedSurface e) ρ) *
        (glueBack hm (Z := Z.reverse) (e.trans (Y.gluedSpaceReverse τ)) he' b).1 ρ) =
      ((n : ℂ)⁻¹) ^ Nat.card C * avg n Y (fun ρ => α.1 ρ * (b (dualLabeling m)).1 ρ) := by
  have := finite_labelings hs Y.reverse τ Z.reverse (e.trans (Y.gluedSpaceReverse τ))
  obtain ⟨_⟩ := nonempty_fintype
    (Y.reverse.GluingLabelings τ Z.reverse (e.trans (Y.gluedSpaceReverse τ)))
  have hq : (qmap Y.reverse τ Z.reverse.toExtendedSurface (e.trans (Y.gluedSpaceReverse τ)) :
      C(Y.carrier, Z.toExtendedSurface.carrier)) = qmap Y τ Z.toExtendedSurface e :=
    ContinuousMap.ext fun _ => rfl
  have h : (fun ρ => α.1 (pull (qmap Y τ Z.toExtendedSurface e) ρ) *
      (glueBack hm (Z := Z.reverse) (e.trans (Y.gluedSpaceReverse τ)) he' b).1 ρ) =
      fun ρ => ∑ m', α.1 (pull (qmap Y τ Z.toExtendedSurface e) ρ) *
        (b m').1 (pull (qmap Y τ Z.toExtendedSurface e) ρ) := by
    funext ρ
    refine (congrArg (α.1 (pull (qmap Y τ Z.toExtendedSurface e) ρ) * ·)
      (glueBack_val_apply hm (Z := Z.reverse) (e.trans (Y.gluedSpaceReverse τ)) he' b
        ρ)).trans ((Finset.mul_sum _ _ _).trans ?_)
    refine Finset.sum_congr rfl fun m' _ => ?_
    exact congrArg (fun k : C(Y.carrier, Z.toExtendedSurface.carrier) =>
      α.1 (pull (qmap Y τ Z.toExtendedSurface e) ρ) * (b m').1 (pull k ρ)) hq
  refine (congrArg (avg n Z.toExtendedSurface) h).trans ((avg_sum hB _ _ _).trans ?_)
  have hterm : ∀ m', avg n Z.toExtendedSurface (fun ρ =>
      α.1 (pull (qmap Y τ Z.toExtendedSurface e) ρ) *
        (b m').1 (pull (qmap Y τ Z.toExtendedSurface e) ρ)) =
      if (dualLabeling m) = m' then ((n : ℂ)⁻¹) ^ Nat.card C * avg n Y (fun ρ => α.1 ρ * (b m').1 ρ)
        else 0 := fun m' => pair_glue_term hG e he C hC1 hC2 m α m' (b m')
  refine (Finset.sum_congr rfl fun m' _ => hterm m').trans ?_
  exact (Finset.sum_ite_eq Finset.univ (dualLabeling m) _).trans (if_pos (Finset.mem_univ _))

lemma pair_glue (hB : BunFinite (ZMod n)) (hs : SurfTop) (hG : PairGlue n) (hm : GlueMem n)
    {Y : ExtendedSurface} {τ : Equiv.Perm Y.boundaryIndex} {Z : LES n}
    (e : Z.toExtendedSurface.carrier ≃ₜ Y.GluedSpace τ)
    (he : Y.IsGluingVia τ Z.toExtendedSurface e)
    (he' : Y.reverse.IsGluingVia τ Z.reverse.toExtendedSurface
      (e.trans (Y.gluedSpaceReverse τ)))
    (C : Set Y.boundaryIndex) (hC1 : ∀ i, τ i ≠ i → (i ∈ C ↔ τ i ∉ C))
    (hC2 : ∀ i ∈ C, τ i ≠ i)
    (a : DirectSum (Y.GluingLabelings τ Z e) fun m => Vsp n ⟨Y, m.1⟩)
    (b : DirectSum (Y.reverse.GluingLabelings τ Z.reverse (e.trans (Y.gluedSpaceReverse τ)))
      fun m => Vsp n ⟨Y.reverse, m.1⟩) :
    pair hB Z (glueBack hm e he a)
        (glueBack hm (Z := Z.reverse) (e.trans (Y.gluedSpaceReverse τ)) he' b) =
      ∑ᶠ m : Y.GluingLabelings τ Z e,
        ((n : ℂ)⁻¹) ^ Nat.card C * pair hB ⟨Y, m.1⟩ (a m) (b (dualLabeling m)) := by
  rw [pair_apply]
  refine (avg_glue_left hB hs hm e he a _).trans (finsum_congr fun m => ?_)
  exact avg_glue_right hB hs hG hm e he he' C hC1 hC2 m (a m) b

variable (n) in
/-- `S(a) = 1/n` -/
def sc : Lab n → ℂˣ := fun _ => Units.mk0 ((n : ℂ)⁻¹) (inv_ne_zero (Nat.cast_ne_zero.2
  (NeZero.ne n)))

lemma finprod_sc (hs : SurfTop) (Y : ExtendedSurface) (C : Set Y.boundaryIndex)
    (f : Y.boundaryIndex → Lab n) :
    (∏ᶠ i ∈ C, (sc n (f i) : ℂ)) = ((n : ℂ)⁻¹) ^ Nat.card C := by
  have := (hs Y).2.2.2.1
  have hC : C.Finite := Set.toFinite C
  rw [finprod_mem_eq_finite_toFinset_prod _ hC, Nat.card_eq_card_finite_toFinset hC]
  simp only [sc, Units.val_mk0, Finset.prod_const]

variable (n) (h1 : MapMem n) (h2 : IsoInv n) (h3 : VspFinite n)

end Duality

open PreFunctor Duality

variable (n : ℕ) [NeZero n] (h1 : MapMem n) (h2 : IsoInv n) (h3 : VspFinite n)

/-- The scalars `S(a) = 1/n` of (2.3) for `preMF`. -/
def PreFunctor.preMF.S : Lab n → ℂˣ := sc n

/-- The pairing `⟨φ, ψ⟩ = avg (φ ψ)` of (2.3) for `preMF`. -/
def PreFunctor.preMF.pairing (hB : BunFinite (ZMod n)) :
    ∀ Y, (preMF n h1 h2 h3).space Y →ₗ[ℂ] (preMF n h1 h2 h3).space Y.reverse →ₗ[ℂ] ℂ :=
  fun Y => pair hB Y

/-- The pairing of (2.3) for `preMF` is perfect. -/
theorem PreFunctor.preMF.pairing_bijective (hB : BunFinite (ZMod n)) (hc : ConjMem n)
    (hp : AvgPos n) (hr : AvgRev n) :
    ∀ Y, Function.Bijective (preMF.pairing n h1 h2 h3 hB Y) :=
  fun Y => pair_bijective hB hc hp hr h3 Y

/-- (2.3)(i) for `preMF`: the pairings of `Y` and `-Y` are adjoint. -/
theorem PreFunctor.preMF.pairing_reverse (hB : BunFinite (ZMod n)) (hr : AvgRev n) :
    ∀ (Y : LabeledExtendedSurface (Lab n)) (r : Y.reverse.reverse.Hom Y),
    (∃ h, (Quot.mk _ h : MappingClass _ _) = r.toExtendedMorphism.mappingClass ∧
      ∀ z, Homeo.toHomeomorph h z = z) →
    r.toExtendedMorphism.framing = 0 →
      ∀ x y, preMF.pairing n h1 h2 h3 hB Y x y =
        preMF.pairing n h1 h2 h3 hB Y.reverse y (((preMF n h1 h2 h3).map r).symm x) := by
  intro Y r
  rintro ⟨h, hh, hid⟩ _ x y
  exact pair_reverse n h1 h2 h3 hB hr Y r h hh hid x y

/-- (2.3)(ii) for `preMF`: `⟨f_* x, f⁻_* y⟩ = ⟨x, y⟩`. -/
theorem PreFunctor.preMF.pairing_map (hB : BunFinite (ZMod n)) (hM : AvgMap n) :
    ∀ {Y₁ Y₂ : LabeledExtendedSurface (Lab n)} (f : Y₁.Hom Y₂)
    (f' : Y₁.reverse.Hom Y₂.reverse),
    (∃ h h', (Quot.mk _ h : MappingClass _ _) = f.toExtendedMorphism.mappingClass ∧
      (Quot.mk _ h' : MappingClass _ _) = f'.toExtendedMorphism.mappingClass ∧
      ∀ z, Homeo.toHomeomorph h z = Homeo.toHomeomorph h' z) →
    f'.toExtendedMorphism.framing = -f.toExtendedMorphism.framing →
      ∀ x y, preMF.pairing n h1 h2 h3 hB Y₂ ((preMF n h1 h2 h3).map f x)
          ((preMF n h1 h2 h3).map f' y) = preMF.pairing n h1 h2 h3 hB Y₁ x y := by
  intro Y₁ Y₂ f f'
  rintro ⟨h, h', hh, hh', hpt⟩ _ x y
  exact pair_map n h1 h2 h3 hB hM f f' h h' hh hh' hpt x y

/-- (2.3)(iii) for `preMF`: multiplicativity of the pairing under (2.1). -/
theorem PreFunctor.preMF.pairing_disjointUnion (hm : DuMem n) (hb : DuBij n hm)
    (hB : BunFinite (ZMod n)) (hD : AvgDu n) :
    ∀ {Y₁ Y₂ Z : LabeledExtendedSurface (Lab n)} (e : _ ≃ₜ _ ⊕ _)
    (he : Y₁.IsDisjointUnionVia Y₂ Z e)
    (he' : Y₁.reverse.IsDisjointUnionVia Y₂.reverse Z.reverse e) α₁ α₂ β₁ β₂,
    preMF.pairing n h1 h2 h3 hB Z ((preMF.duIso n h1 h2 h3 hm hb e he).symm (α₁ ⊗ₜ α₂))
        ((preMF.duIso n h1 h2 h3 hm hb (Y₁ := Y₁.reverse) (Y₂ := Y₂.reverse) (Z := Z.reverse)
          e he').symm (β₁ ⊗ₜ β₂)) =
      preMF.pairing n h1 h2 h3 hB Y₁ α₁ β₁ * preMF.pairing n h1 h2 h3 hB Y₂ α₂ β₂ :=
  fun e he he' α₁ α₂ β₁ β₂ => pair_du n hB hm hD e he he' α₁ α₂ β₁ β₂

/-- (2.3)(iv) for `preMF`: `⟨⊕ αₓ, ⊕ βₓ⟩ = Σₓ S(x) ⟨αₓ, βₓ⟩` under (2.2), for every choice `C`
of one circle per glued pair; the summand of `-Y` is the one labeled by the duals. -/
theorem PreFunctor.preMF.pairing_gluing (gm : GlueMem n) (gb : GlueBij n gm)
    (hB : BunFinite (ZMod n)) (hs : SurfTop) (hG : PairGlue n) :
    ∀ {Y : ExtendedSurface} {τ : Equiv.Perm Y.boundaryIndex}
    {Z : LabeledExtendedSurface (Lab n)} (e : _ ≃ₜ Y.GluedSpace τ)
    (he : Y.IsGluingVia τ Z.toExtendedSurface e)
    (he' : Y.reverse.IsGluingVia τ Z.reverse.toExtendedSurface (e.trans (Y.gluedSpaceReverse τ)))
    (C : Set Y.boundaryIndex),
    (∀ i, τ i ≠ i → (i ∈ C ↔ τ i ∉ C)) → (∀ i ∈ C, τ i ≠ i) → ∀ α β,
      preMF.pairing n h1 h2 h3 hB Z α β =
      ∑ᶠ m : Y.GluingLabelings τ Z e, (∏ᶠ i ∈ C, (preMF.S n (m.1 i) : ℂ)) *
        preMF.pairing n h1 h2 h3 hB ⟨Y, m.1⟩ (preMF.glIso n h1 h2 h3 gm gb (Z := Z) e he α m)
          (preMF.glIso n h1 h2 h3 gm gb (Z := Z.reverse) _ he' β (dualLabeling m)) := by
  intro Y τ Z e he he' C hC1 hC2 α β
  have hα : glueBack gm e he (preMF.glIso n h1 h2 h3 gm gb e he α) = α :=
    (LinearEquiv.ofBijective (glueBack gm e he) (gb _ _ _ e he)).apply_symm_apply α
  have hβ : glueBack gm (Z := Z.reverse) (e.trans (Y.gluedSpaceReverse τ)) he'
      (preMF.glIso n h1 h2 h3 gm gb (Z := Z.reverse) _ he' β) = β :=
    (LinearEquiv.ofBijective _ (gb _ _ _ _ he')).apply_symm_apply β
  refine Eq.trans ?_ ((pair_glue hB hs hG gm e he he' C hC1 hC2 _ _).trans
    (finsum_congr fun m => by rw [← finprod_sc hs Y C m.1]; rfl))
  show pair hB Z α β = _
  conv_lhs => rw [← hα, ← hβ]

end DijkgraafWitten

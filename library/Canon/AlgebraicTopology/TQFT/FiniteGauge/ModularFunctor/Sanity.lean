import Canon.AlgebraicTopology.TQFT.FiniteGauge.ModularFunctor
import Canon.AlgebraicTopology.TQFT.FiniteGauge.Untwisted.Sanity
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Sanity
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction
import Canon.Lemmas.ModularFunctor.PantsCharges
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.RepresentationTheory.Character

open CategoryTheory Coalgebra PrincipalBundle ModularFunctor.LabelSet DijkgraafWitten
open DijkgraafWitten.UntwistedSanity
open scoped TensorProduct MatrixGroups InnerProductSpace ENNReal

universe u v w

noncomputable section

namespace DijkgraafWitten.ModularFunctorSanity

/-- The right comodule `x ↦ x ⊗ g` of a group-like element `g`. -/
def gradedComodule {C M : Type*} [AddCommGroup C] [Module ℂ C] [Coalgebra ℂ C] [AddCommGroup M]
    [Module ℂ M] (g : C) (hg : IsGroupLikeElem ℂ g) : RightComodule ℂ C M where
  coact := (TensorProduct.mk ℂ M C).flip g
  coassoc := LinearMap.ext fun x => by
    simp only [LinearMap.rTensor_comp_flip_mk, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply, TensorProduct.assoc_tmul,
      LinearMap.lTensor_tmul, hg.comul_eq_tmul_self]
  coact_counit := LinearMap.ext fun x => by
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearMap.flip_apply,
      TensorProduct.mk_apply, LinearMap.lTensor_tmul, hg.counit_eq_one, TensorProduct.rid_tmul,
      one_smul, LinearMap.id_coe, id_eq]

/-- Two comodules graded by the same group-like: every linear map is a comodule map.
Catalogue: qt-def-conformal-block-2. -/
theorem conformalBlock_graded_self {C E W : Type*} [AddCommGroup C] [Module ℂ C] [Coalgebra ℂ C]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup W] [Module ℂ W] (g : C)
    (hg : IsGroupLikeElem ℂ g) :
    (gradedComodule (M := E) g hg).conformalBlock (gradedComodule (M := W) g hg) = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  change (gradedComodule (M := E) g hg).coact ∘ₗ f =
    f.rTensor C ∘ₗ (gradedComodule (M := W) g hg).coact
  exact LinearMap.ext fun x => by
    simp only [gradedComodule, LinearMap.coe_comp, Function.comp_apply, LinearMap.flip_apply,
      TensorProduct.mk_apply, LinearMap.rTensor_comp_flip_mk]

/-- Non-instance: `id : ℂ → ℂ` from the `h`-graded to the `g`-graded line, `g ≠ h`, is not a
comodule map. Catalogue: qt-def-conformal-block-2. -/
theorem id_not_mem_conformalBlock {C : Type*} [AddCommGroup C] [Module ℂ C] [Coalgebra ℂ C]
    {g h : C} (hg : IsGroupLikeElem ℂ g) (hh : IsGroupLikeElem ℂ h) (hgh : g ≠ h) :
    (LinearMap.id : ℂ →ₗ[ℂ] ℂ) ∉
      (gradedComodule (M := ℂ) g hg).conformalBlock (gradedComodule (M := ℂ) h hh) := by
  intro hmem
  have h1 := LinearMap.congr_fun (show (gradedComodule (M := ℂ) g hg).coact ∘ₗ LinearMap.id =
    (LinearMap.id : ℂ →ₗ[ℂ] ℂ).rTensor C ∘ₗ (gradedComodule (M := ℂ) h hh).coact from hmem) 1
  simp only [gradedComodule, LinearMap.comp_apply, LinearMap.id_apply, LinearMap.rTensor_id,
    LinearMap.flip_apply, TensorProduct.mk_apply] at h1
  have h2 := congrArg (TensorProduct.lid ℂ C) h1
  simp only [TensorProduct.lid_tmul, one_smul] at h2
  exact hgh h2

/-- The identity of a comodule is a comodule map. -/
lemma id_mem_conformalBlock {C E : Type*} [AddCommGroup C] [Module ℂ C] [Coalgebra ℂ C]
    [AddCommGroup E] [Module ℂ E] (P : RightComodule ℂ C E) :
    LinearMap.id ∈ P.conformalBlock P := by
  show P.coact ∘ₗ LinearMap.id = LinearMap.id.rTensor C ∘ₗ P.coact
  rw [LinearMap.rTensor_id, LinearMap.comp_id, LinearMap.id_comp]

/-- Normalisation (FQ (A.8) for `E = E_λ`, where `f ⊗ e ↦ f(e)` is `id ⊗ e ↦ e`): in the block of
a comodule in itself the identity has norm `1`. Catches the factor `dim E_λ` (norm `(dim E_λ)²`) and the unscaled trace (norm `dim E_λ`).
Catalogue: qt-def-conformal-block-2. -/
theorem conformalBlockInner_id_self {C E : Type*} [AddCommGroup C] [Module ℂ C] [Coalgebra ℂ C]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [Nontrivial E]
    (P : RightComodule ℂ C E) :
    P.conformalBlockInner P ⟨_, id_mem_conformalBlock P⟩ ⟨_, id_mem_conformalBlock P⟩ = 1 := by
  have h : (Module.finrank ℂ E : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  show (Module.finrank ℂ E : ℂ)⁻¹ *
    LinearMap.trace ℂ E (LinearMap.adjoint LinearMap.id ∘ₗ LinearMap.id) = 1
  rw [LinearMap.adjoint_id, LinearMap.comp_id, LinearMap.trace_id, inv_mul_cancel₀ h]

/-- A one-dimensional `E_λ = ℂ` (e.g. the trivial label): `⟪f, g⟫ = ⟪f 1, g 1⟫_{E(Y)}`, the inner
product of `E(Y)` on the values. Catches dividing by `dim E(Y)` in place of `dim E_λ`, and the
arguments swapped (`tr(g† f)`, conjugate-linear in `g`).
Catalogue: qt-def-conformal-block-2. -/
theorem conformalBlockInner_line {C E : Type*} [AddCommGroup C] [Module ℂ C] [Coalgebra ℂ C]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (P : RightComodule ℂ C E) (Q : RightComodule ℂ C ℂ) (f g : P.conformalBlock Q) :
    P.conformalBlockInner Q f g = ⟪(f : ℂ →ₗ[ℂ] E) 1, (g : ℂ →ₗ[ℂ] E) 1⟫_ℂ := by
  rw [RightComodule.conformalBlockInner, Module.finrank_self, Nat.cast_one, inv_one, one_mul,
    LinearMap.trace_eq_sum_inner _ (OrthonormalBasis.singleton Unit ℂ)]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
    OrthonormalBasis.singleton_apply, LinearMap.comp_apply, LinearMap.adjoint_inner_right]

/-- Label slots: `λ` sits on circle `0` and the circles `1, 2` carry the duals, so
`N^λ_{μ̂ν̂} = dim V(P, λ, μ, ν)`. Catches dropping the duals and dualising circle `0`.
Catalogue: qt-def-fusion-coefficients. -/
theorem fusionCoeff_dual_dual {L : Type} [ModularFunctor.LabelSet L] [Finite L]
    (V : ModularFunctor L) (P : ModularFunctor.StandardSurface 3) (l m n : L) :
    V.fusionCoeff P l (dual m) (dual n) = Module.finrank ℂ ((V.space (P.labeled ![l, m, n]))) := by
  rw [ModularFunctor.fusionCoeff, ModularFunctor.LabelSet.dual_dual,
    ModularFunctor.LabelSet.dual_dual]

/-- Two boundary circles whose parametrisations agree after an injective map are equal
(distinct circles have disjoint images). -/
lemma eq_of_param {X : ExtendedSurface} {T : Type*} {g : X.carrier → T}
    (hg : Function.Injective g) (t₀ : stdPLCircle) {i j : X.boundaryIndex}
    (h : ∀ t, g (X.param i t) = g (X.param j t)) : i = j := by
  by_contra hij
  exact Set.disjoint_left.1 (X.param_disjoint hij) ⟨t₀, rfl⟩ ⟨t₀, (hg (h t₀)).symm⟩

/-- A direct sum all of whose summands but one are zero has the dimension of that one. -/
lemma finrank_directSum_of_subsingleton {ι : Type*} [DecidableEq ι] (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)] (i₀ : ι)
    (h : ∀ i, i ≠ i₀ → Subsingleton (M i)) :
    Module.finrank ℂ (DirectSum ι M) = Module.finrank ℂ (M i₀) := by
  refine (LinearEquiv.ofLinearMap (DirectSum.component ℂ ι M i₀) (DirectSum.lof ℂ ι M i₀)
    (DirectSum.component_comp_lof_same ℂ i₀) ?_).finrank_eq
  refine LinearMap.ext fun x => DirectSum.ext_component ℂ fun i => ?_
  by_cases hi : i = i₀
  · subst hi
    exact DirectSum.component.lof_self ℂ _ _
  · exact (h i hi).elim _ _

open scoped Classical in
/-- Helper (the pattern of `StandardSurface.Capping`): circle `c` of the standard pair of pants `P`
capped with a disk is an annulus. `W ≅ P ⊔ D` (all labels `1`), the circle `capped` of `W` is
circle `c` of `P` and `cap` is the circle of `D`, `A ≅ W_g` glued along `capped ↔ cap`, and
circle `a` of `A` comes from circle `f a` of `P`. -/
structure PantsCapping (L : Type) [ModularFunctor.LabelSet L]
    (P : ModularFunctor.StandardSurface 3) (c : Fin 3) (f : Fin 2 → Fin 3) where
  /-- The annulus `A`. -/
  annulus : ModularFunctor.StandardSurface 2
  isAnnulus : annulus.IsAnnulus
  /-- The disk `D`. -/
  disk : ModularFunctor.StandardSurface 1
  isDisk : disk.IsDisk
  /-- The surface `W = P ⊔ D`. -/
  surface : ExtendedSurface
  /-- The identification `W ≅ P ⊔ D`. -/
  disjointUnion : surface.carrier ≃ₜ P.carrier ⊕ disk.carrier
  isDisjointUnionVia : LabeledExtendedSurface.IsDisjointUnionVia (P.labeled fun _ => (one : L))
    (disk.labeled fun _ => one) ⟨surface, fun _ => one⟩ disjointUnion
  /-- The circle of `W` that is circle `c` of `P`. -/
  capped : surface.boundaryIndex
  disjointUnion_capped : ∀ t, disjointUnion (surface.param capped t) =
    .inl (P.param (P.numbering c) t)
  /-- The circle of `W` that is the circle of `D`. -/
  cap : surface.boundaryIndex
  disjointUnion_cap : ∀ t, disjointUnion (surface.param cap t) =
    .inr (disk.param (disk.numbering 0) t)
  /-- The identification `A ≅ W_g`. -/
  gluing : annulus.carrier ≃ₜ surface.GluedSpace (Equiv.swap capped cap)
  isGluingVia : surface.IsGluingVia (Equiv.swap capped cap) annulus.toExtendedSurface gluing
  gluing_param : ∀ a : Fin 2, ∃ i,
    (∀ t, gluing (annulus.param (annulus.numbering a) t) =
      surface.gluingMap _ (surface.param i t)) ∧
    ∀ t, disjointUnion (surface.param i t) = .inl (P.param (P.numbering (f a)) t)

open scoped Classical in
/-- The summand indices of (2.2) for `A ≅ W_g` labelled by `l ∘ f`. -/
abbrev PantsCapping.Labelings {L : Type} [ModularFunctor.LabelSet L]
    {P : ModularFunctor.StandardSurface 3} {c : Fin 3} {f : Fin 2 → Fin 3}
    (K : PantsCapping L P c f) (l : Fin 3 → L) : Type :=
  K.surface.GluingLabelings (Equiv.swap K.capped K.cap) (K.annulus.labeled (l ∘ f)) K.gluing

open scoped Classical in
/-- Capping a circle labelled `1` does not change the dimension,
`dim V(P, l) = dim V(A, l ∘ f)` when `l c = 1`. By (2.2) `V(A) = ⊕ₓ V(W, (l, x, x̂))`, by (2.1)
`V(W, (l, x, x̂)) = V(P, …) ⊗ V(D, x̂)`, and by (2.5) only `x̂ = 1` contributes, once. -/
theorem PantsCapping.finrank_eq {L : Type} [ModularFunctor.LabelSet L] [Finite L]
    (V : ModularFunctor L) {P : ModularFunctor.StandardSurface 3} {c : Fin 3} {f : Fin 2 → Fin 3}
    (K : PantsCapping L P c f) (hfc : ∀ a, f a ≠ c) (hf : ∀ c', c' ≠ c → ∃ a, f a = c')
    (l : Fin 3 → L) (hl : l c = one) :
    Module.finrank ℂ ((V.space (P.labeled l))) =
      Module.finrank ℂ ((V.space (K.annulus.labeled (l ∘ f)))) := by
  have t₀ : stdPLCircle := P.circle.symm 1
  obtain ⟨hgeom, -, -⟩ := K.isDisjointUnionVia
  obtain ⟨-, -, -, -, -, -, hcirc, hP, -⟩ := hgeom
  have hW : ∀ {i j : K.surface.boundaryIndex} {x : stdPLCircle → P.carrier ⊕ K.disk.carrier},
      (∀ t, K.disjointUnion (K.surface.param i t) = x t) →
        (∀ t, K.disjointUnion (K.surface.param j t) = x t) → i = j := fun hi hj =>
    eq_of_param K.disjointUnion.injective t₀ fun t => (hi t).trans (hj t).symm
  have hne : K.capped ≠ K.cap := fun h => Sum.inl_ne_inr
    ((K.disjointUnion_capped t₀).symm.trans (h ▸ K.disjointUnion_cap t₀))
  have hτcap : (Equiv.swap K.capped K.cap) K.cap = K.capped := Equiv.swap_apply_right _ _
  have hτcapped : (Equiv.swap K.capped K.cap) K.capped = K.cap := Equiv.swap_apply_left _ _
  have key : ∀ m : K.Labelings l, m.1 K.cap = one → ∀ c' j,
      (∀ t, K.disjointUnion (K.surface.param j t) = .inl (P.param (P.numbering c') t)) →
        m.1 j = l c' := by
    intro m hm c' j hj
    by_cases hc : c' = c
    · subst hc
      obtain rfl : j = K.capped := hW hj K.disjointUnion_capped
      have h1 := m.2.1 K.cap (by rw [hτcap]; exact hne)
      rw [hτcap, hm, dual_one] at h1
      rw [h1, hl]
    · obtain ⟨a, rfl⟩ := hf c' hc
      obtain ⟨i, h₂, h₁⟩ := K.gluing_param a
      obtain rfl : j = i := hW hj h₁
      have hjc : j ≠ K.capped := by
        rintro rfl
        refine hfc a (P.numbering.injective (eq_of_param (g := id) Function.injective_id t₀
          fun t => Sum.inl_injective ((h₁ t).symm.trans (K.disjointUnion_capped t))))
      have hjcap : j ≠ K.cap := by
        rintro rfl
        exact Sum.inl_ne_inr ((h₁ t₀).symm.trans (K.disjointUnion_cap t₀))
      rw [m.2.2 _ j (Equiv.swap_apply_of_ne_of_ne hjc hjcap) h₂]
      simp only [ModularFunctor.StandardSurface.labeled, Function.comp_apply,
        Equiv.symm_apply_apply]
  have hcap : ∀ {j : K.surface.boundaryIndex} {i : K.disk.boundaryIndex},
      (∀ t, K.disjointUnion (K.surface.param j t) = .inr (K.disk.param i t)) → j = K.cap := by
    intro j i hj
    obtain ⟨-, i₀, hall, -⟩ := K.isDisk
    obtain rfl : i = K.disk.numbering 0 := (hall i).trans (hall _).symm
    exact hW hj K.disjointUnion_cap
  choose w hw using hP
  have hdu : ∀ m : K.Labelings l, LabeledExtendedSurface.IsDisjointUnionVia
      ⟨P.toExtendedSurface, fun i => m.1 (w i)⟩ ⟨K.disk.toExtendedSurface, fun _ => m.1 K.cap⟩
      ⟨K.surface, m.1⟩ K.disjointUnion := fun m =>
    ⟨K.isDisjointUnionVia.1, fun j i hj => congrArg m.1 (hW hj (hw i)),
      fun j i hj => congrArg m.1 (hcap hj)⟩
  have hsub : ∀ m : K.Labelings l, m.1 K.cap ≠ one → Subsingleton (V.space ⟨K.surface, m.1⟩) := by
    intro m hm
    refine (Module.finrank_zero_iff (R := ℂ)).1 ?_
    rw [(V.disjointUnion.iso _ (hdu m)).finrank_eq, Module.finrank_tensorProduct,
      (V.disk ⟨K.disk.toExtendedSurface, fun _ => m.1 K.cap⟩ K.isDisk (K.disk.numbering 0)).2 hm,
      mul_zero]
  let m₀ : K.Labelings l :=
    ⟨fun i => if i = K.cap ∨ i = K.capped then one else
      if h : ∃ j, ∀ t, K.gluing (K.annulus.param j t) = K.surface.gluingMap _ (K.surface.param i t)
      then (K.annulus.labeled (l ∘ f)).label h.choose else one, fun i hi => by
      have h' : i = K.cap ∨ i = K.capped := by
        by_contra h
        rw [not_or] at h
        exact hi (Equiv.swap_apply_of_ne_of_ne h.2 h.1)
      have h'' : (Equiv.swap K.capped K.cap) i = K.cap ∨
          (Equiv.swap K.capped K.cap) i = K.capped := by
        rcases h' with rfl | rfl
        · exact Or.inr hτcap
        · exact Or.inl hτcapped
      simp only [if_pos h', if_pos h'', dual_one], fun j i hi hj => by
      have h' : ¬(i = K.cap ∨ i = K.capped) := by
        rintro (rfl | rfl)
        · exact hne (hτcap.symm.trans hi)
        · exact hne (hi.symm.trans hτcapped)
      have hex : ∃ j, ∀ t, K.gluing (K.annulus.param j t) =
          K.surface.gluingMap (Equiv.swap K.capped K.cap) (K.surface.param i t) := ⟨j, hj⟩
      simp only [if_neg h', dif_pos hex]
      exact congrArg (K.annulus.labeled (l ∘ f)).label
        (eq_of_param K.gluing.injective t₀ fun t => (hex.choose_spec t).trans (hj t).symm)⟩
  have hm₀ : m₀.1 K.cap = one := if_pos (Or.inl rfl)
  have huniq : ∀ m : K.Labelings l, m.1 K.cap = one → m = m₀ := by
    intro m hm
    refine Subtype.ext (funext fun j => ?_)
    rcases hcirc j with ⟨i, hi⟩ | ⟨i, hi⟩
    · obtain ⟨c', rfl⟩ := P.numbering.surjective i
      rw [key m hm c' j hi, key m₀ hm₀ c' j hi]
    · rw [hcap hi, hm, hm₀]
  have hlab : (⟨P.toExtendedSurface, fun i => m₀.1 (w i)⟩ : LabeledExtendedSurface L) =
      P.labeled l := by
    simp only [ModularFunctor.StandardSurface.labeled]
    congr 1
    funext i
    refine key m₀ hm₀ _ _ ?_
    rw [Equiv.apply_symm_apply]
    exact hw i
  have e₁ := (V.gluing.iso (Z := K.annulus.labeled (l ∘ f)) K.gluing K.isGluingVia).finrank_eq
  have e₂ := finrank_directSum_of_subsingleton (fun m : K.Labelings l => V.space ⟨K.surface, m.1⟩)
    m₀ fun m hm => hsub m fun h => hm (huniq m h)
  have e₃ := (V.disjointUnion.iso _ (hdu m₀)).finrank_eq
  have e₄ := (V.disk ⟨K.disk.toExtendedSurface, fun _ => m₀.1 K.cap⟩ K.isDisk
    (K.disk.numbering 0)).1 hm₀
  rw [Module.finrank_tensorProduct, e₄, mul_one, hlab] at e₃
  exact (e₁.trans (e₂.trans e₃)).symm

/-- Test (Rowell–Wang): `N^k_{0j} = δ_{kj}`, fusing with the vacuum leaves a label unchanged, for
every modular functor and every decomposition of `P` as an annulus glued to a disk along circle
`1` (capping: `1̂ = 1`, the gluing (2.2), disjoint union (2.1) and disk (2.5) axioms give
`V(P, k, 1, ĵ) ≅ V(A, k, ĵ)`, and the annulus axiom (2.6) gives dimension `δ_{kj}`). Catches
dropping the duals (which would give `δ_{k ĵ}`).
Catalogue: qt-def-fusion-coefficients. -/
theorem fusionCoeff_one_right {L : Type} [ModularFunctor.LabelSet L] [Finite L] [DecidableEq L]
    (V : ModularFunctor L) (P : ModularFunctor.StandardSurface 3) (K : PantsCapping L P 1 ![0, 2])
    (k j : L) : V.fusionCoeff P k one j = if k = j then 1 else 0 := by
  rw [ModularFunctor.fusionCoeff, dual_one]
  refine (K.finrank_eq V (by decide) (by decide) ![k, one, dual j] rfl).trans ?_
  have hA := V.annulus (K.annulus.labeled (![k, one, dual j] ∘ ![0, 2])) K.isAnnulus
    (K.annulus.numbering 0) (K.annulus.numbering 1) (K.annulus.numbering.injective.ne (by decide))
  simp only [Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd,
    ModularFunctor.StandardSurface.labeled, Function.comp_apply, Equiv.symm_apply_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val,
    ne_eq] at hA
  split_ifs with hkj
  · exact hA.1 (by rw [hkj, dual_dual])
  · exact hA.2 (by rwa [dual_dual])

/-- The vacuum on the positive circle: `N^0_{μν} = δ_{μ ν̂}` (FQ's `N^0_{μν} = 1` iff `ν = μ*`),
for every decomposition of `P` as an annulus glued to a disk along circle `0`: capping gives
`V(P, 1, μ̂, ν̂) ≅ V(A, μ̂, ν̂)`, of dimension `1` iff `μ̂ = ν` by the annulus axiom (2.6).
Catalogue: qt-def-fusion-coefficients. -/
theorem fusionCoeff_one_left {L : Type} [ModularFunctor.LabelSet L] [Finite L] [DecidableEq L]
    (V : ModularFunctor L) (P : ModularFunctor.StandardSurface 3) (K : PantsCapping L P 0 ![1, 2])
    (m n : L) : V.fusionCoeff P one m n = if m = dual n then 1 else 0 := by
  rw [ModularFunctor.fusionCoeff]
  refine (K.finrank_eq V (by decide) (by decide) ![one, dual m, dual n] rfl).trans ?_
  have hA := V.annulus (K.annulus.labeled (![one, dual m, dual n] ∘ ![1, 2])) K.isAnnulus
    (K.annulus.numbering 0) (K.annulus.numbering 1) (K.annulus.numbering.injective.ne (by decide))
  simp only [Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd,
    ModularFunctor.StandardSurface.labeled, Function.comp_apply, Equiv.symm_apply_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val,
    ne_eq] at hA
  split_ifs with hmn
  · exact hA.1 (by rw [hmn])
  · exact hA.2 fun h => hmn (by rw [dual_dual] at h; rw [← h, dual_dual])

/-! ### Fusion coefficients on the standard pair of pants and in the gauge theory of `ℤ/n` -/

section StandardPants

open StandardSurfaceConstruction PreModularFunctor.BasicSanity

open scoped Classical in
/-- The last circle of the standard pair of pants `Q 2` capped with the standard disk `Q 0`: the
annulus is the standard annulus `Q 1`, circle `k` of which comes from circle `k` of `Q 2`
(`f = ![0, 1]`), for every label set `L`. Every field is the library's capping datum
`capData L 1` of the standard surfaces.
Catalogue: qt-def-fusion-coefficients. -/
noncomputable def pantsCappingLast (L : Type) [ModularFunctor.LabelSet L] :
    PantsCapping L (Q 2) 2 ![0, 1] where
  annulus := Q 1
  isAnnulus := A_isAnnulus
  disk := Q 0
  isDisk := D_isDisk
  surface := (capData L 1).surface
  disjointUnion := (capData L 1).disjointUnion
  isDisjointUnionVia := (capData L 1).isDisjointUnionVia
  capped := (capData L 1).last
  disjointUnion_capped := (capData L 1).disjointUnion_last
  cap := (capData L 1).cap
  disjointUnion_cap := (capData L 1).disjointUnion_cap
  gluing := (capData L 1).gluing
  isGluingVia := (capData L 1).isGluingVia
  gluing_param := fun a => by
    have h : (![0, 1] : Fin 2 → Fin 3) a = a.castSucc := by fin_cases a <;> rfl
    rw [h]
    exact (capData L 1).gluing_param a

/-- The capping is not degenerate: the two circles of `Q 2 ⊔ Q 0` that it glues, the last circle
of `Q 2` and the circle of the disk, are different circles.
Catalogue: qt-def-fusion-coefficients. -/
theorem pantsCappingLast_capped_ne_cap (L : Type) [ModularFunctor.LabelSet L] :
    (pantsCappingLast L).capped ≠ (pantsCappingLast L).cap :=
  (capping_sep L 1).1

/-- The vacuum on the last circle of the standard pair of pants `Q 2`: `N^k_{j 1} = δ_{kj}` for
every modular functor `V`. Capping circle `2` (labelled `1̂ = 1`) gives
`V(P, k, ĵ, 1) ≅ V(A, k, ĵ)` by the gluing (2.2), disjoint union (2.1) and disk (2.5) axioms,
and the annulus axiom (2.6) gives dimension `1` iff `k = j`.
Catalogue: qt-def-fusion-coefficients. -/
theorem fusionCoeff_one_last {L : Type} [ModularFunctor.LabelSet L] [Finite L] [DecidableEq L]
    (V : ModularFunctor L) (k j : L) :
    V.fusionCoeff (Q 2) k j one = if k = j then 1 else 0 := by
  rw [ModularFunctor.fusionCoeff, dual_one]
  refine ((pantsCappingLast L).finrank_eq V (by decide) (by decide) ![k, dual j, one] rfl).trans ?_
  have hA := V.annulus ((pantsCappingLast L).annulus.labeled (![k, dual j, one] ∘ ![0, 1]))
    (pantsCappingLast L).isAnnulus ((pantsCappingLast L).annulus.numbering 0)
    ((pantsCappingLast L).annulus.numbering 1)
    ((pantsCappingLast L).annulus.numbering.injective.ne (by decide))
  simp only [Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd,
    ModularFunctor.StandardSurface.labeled, Function.comp_apply, Equiv.symm_apply_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ne_eq] at hA
  split_ifs with hkj
  · exact hA.1 (by rw [hkj, dual_dual])
  · exact hA.2 (by rwa [dual_dual])

/-- Surfaces related by a morphism of labelled surfaces have the same fusion coefficients: the
number does not depend on the pair of pants beyond the isomorphism class of the labelled
surface. -/
theorem fusionCoeff_eq_of_hom {L : Type} [ModularFunctor.LabelSet L] [Finite L]
    (V : ModularFunctor L) (P P' : ModularFunctor.StandardSurface 3) (l m n : L)
    (f : (P.labeled ![l, dual m, dual n]).Hom (P'.labeled ![l, dual m, dual n])) :
    V.fusionCoeff P l m n = V.fusionCoeff P' l m n :=
  (V.map f).finrank_eq

/-- The symmetry `N^λ_{μν} = N^λ_{νμ}`, for a pair of pants with a morphism that exchanges the
two negatively parametrised circles. -/
theorem fusionCoeff_comm_of_hom {L : Type} [ModularFunctor.LabelSet L] [Finite L]
    (V : ModularFunctor L) (P : ModularFunctor.StandardSurface 3) (l m n : L)
    (f : (P.labeled ![l, dual m, dual n]).Hom (P.labeled ![l, dual n, dual m])) :
    V.fusionCoeff P l m n = V.fusionCoeff P l n m :=
  (V.map f).finrank_eq

/-- The example: in the gauge theory of `ℤ/n` fusing with the vacuum returns the same label,
`N^k_{j 1} = δ_{kj}`, for all `n²` labels. -/
theorem fusionCoeff_gauge_one_last (n : ℕ) [NeZero n] (k j : DijkgraafWitten.Lab n) :
    (dwModularFunctor n).fusionCoeff (Q 2) k j one = if k = j then 1 else 0 :=
  fusionCoeff_one_last _ k j

/-- The example: values in the gauge theory of `ℤ/3`. The flux `(1, 0)` fused with the vacuum is
`(1, 0)` with multiplicity one and never `(2, 0)`, its dual, nor the charge `(0, 1)`. -/
theorem fusionCoeff_gauge_three :
    (dwModularFunctor 3).fusionCoeff (Q 2) (1, 0) (1, 0) one = 1 ∧
      (dwModularFunctor 3).fusionCoeff (Q 2) (2, 0) (1, 0) one = 0 ∧
        (dwModularFunctor 3).fusionCoeff (Q 2) (0, 1) (1, 0) one = 0 ∧
          (dwModularFunctor 3).fusionCoeff (Q 2) one one one = 1 := by
  simp only [fusionCoeff_gauge_one_last]
  refine ⟨if_pos ?_, if_neg ?_, if_neg ?_, if_pos ?_⟩ <;> decide

/-- The fusion matrices of the gauge theory with the vacuum sum to one: each label occurs in
exactly one channel. -/
theorem sum_fusionCoeff_gauge_one_last (n : ℕ) [NeZero n] (j : DijkgraafWitten.Lab n) :
    ∑ k, (dwModularFunctor n).fusionCoeff (Q 2) k j one = 1 := by
  simp [fusionCoeff_gauge_one_last]

end StandardPants

section Charges

open PreModularFunctor.BasicSanity

variable {n : ℕ} [NeZero n] (P : ModularFunctor.StandardSurface 3)

/-- Charge is conserved: `N^λ_{μν} = 0` in the gauge theory of `ℤ/n` unless the charge of `λ` is
the sum of those of `μ` and `ν`, on every pair of pants (constant changes of gauge). -/
theorem fusionCoeff_gauge_eq_zero (l m k : Lab n) (h : l.2 ≠ m.2 + k.2) :
    (dwModularFunctor n).fusionCoeff P l m k = 0 := by
  obtain ⟨a, ha⟩ := chi_ne_one n (sub_ne_zero.2 h)
  show Module.finrank ℂ (Vsp n (P.labeled ![l, dual m, dual k])) = 0
  suffices hbot : Vsp n (P.labeled ![l, dual m, dual k]) = ⊥ by rw [hbot, finrank_bot]
  rw [eq_bot_iff]
  intro φ hφ
  refine funext fun ρ => ?_
  have e := hφ.equiv ρ (fun _ => a)
  rw [EmptyDisk.cob_const, add_zero] at e
  replace e := e.trans (congrArg (· * φ ρ) (wt_pants P l m k fun _ => a))
  have hc : chi n l.2 a * chi n (-m.2) a * chi n (-k.2) a = chi n (l.2 - (m.2 + k.2)) a := by
    simp only [chi, ← AddChar.map_add_eq_mul]; ring_nf
  rw [hc] at e
  show φ ρ = 0
  by_contra hne
  exact ha (mul_right_cancel₀ hne (e.symm.trans (one_mul _).symm))

/-- Fusion with all three labels non-trivial: pure charges add, `N^{m+k}_{m k} ≠ 0`, on every
pair of pants. -/
theorem fusionCoeff_gauge_add_pos (m k : ZMod n) :
    0 < (dwModularFunctor n).fusionCoeff P (0, m + k) (0, m) (0, k) := by
  let Y := P.labeled ![((0, m + k) : Lab n), dual (0, m), dual (0, k)]
  have : FiniteDimensional ℂ (Vsp n Y) := inferInstanceAs (FiniteDimensional ℂ
    ((dwModularFunctor n).space Y))
  show 0 < Module.finrank ℂ (Vsp n Y)
  exact Module.finrank_pos_iff.2 (nontrivial_Vsp_pants P m k)

/-- Computed in every modular functor with the spaces of the gauge theory of `ℤ/3`, on every pair
of pants: the charge `1` fused with itself gives `2`, which is not trivial, and neither the trivial
label nor `1`. -/
theorem fusionCoeff_dwPre_three_charges (V : ModularFunctor (Lab 3))
    (hV : V.toPreModularFunctor = dwPre 3) (P : ModularFunctor.StandardSurface 3) :
    0 < V.fusionCoeff P (0, 2) (0, 1) (0, 1) ∧ V.fusionCoeff P (0, 1) (0, 1) (0, 1) = 0 ∧
      V.fusionCoeff P one (0, 1) (0, 1) = 0 := by
  have e : ∀ a b c, V.fusionCoeff P a b c = (dwModularFunctor 3).fusionCoeff P a b c := fun a b c =>
    congrArg (fun W : PreModularFunctor (Lab 3) =>
      Module.finrank ℂ (W.space (P.labeled ![a, dual b, dual c]))) hV
  simp only [e]
  exact ⟨fusionCoeff_gauge_add_pos P (1 : ZMod 3) 1, fusionCoeff_gauge_eq_zero P _ _ _ (by decide),
    fusionCoeff_gauge_eq_zero P _ _ _ (by decide)⟩

/-- The previous test is not vacuous: the gauge theory of `ℤ/3` is such a functor, and `Q 2` is
such a pair of pants. -/
theorem fusionCoeff_gauge_three_charges :
    0 < (dwModularFunctor 3).fusionCoeff (StandardSurfaceConstruction.Q 2) (0, 2) (0, 1) (0, 1) ∧
      (dwModularFunctor 3).fusionCoeff (StandardSurfaceConstruction.Q 2) (0, 1) (0, 1) (0, 1) = 0 :=
  ⟨(fusionCoeff_dwPre_three_charges _ rfl _).1, (fusionCoeff_dwPre_three_charges _ rfl _).2.1⟩

end Charges

/-- `ℂ` acting on `ℂⁿ` by scalars has character `χ(ξ) = n ξ`.
Catalogue: qt-def-character-of-a-representation-2. -/
lemma character_fin (n : ℕ) (ξ : ℂ) : Module.character ℂ ℂ (Fin n → ℂ) ξ = n * ξ := by
  have h : DistribSMul.toLinearMap ℂ (Fin n → ℂ) ξ = ξ • LinearMap.id := LinearMap.ext fun _ => rfl
  rw [Module.character, h, map_smul, LinearMap.trace_id, Module.finrank_fin_fun, smul_eq_mul,
    mul_comm]

/-- `χ(1) = dim M`: the character of `ℂ²` at the unit is `2`.
Catalogue: qt-def-character-of-a-representation-2. -/
theorem character_one_fin_two : Module.character ℂ ℂ (Fin 2 → ℂ) 1 = 2 := by
  rw [character_fin]; norm_num

/-- The character of the zero representation vanishes.
Catalogue: qt-def-character-of-a-representation-2. -/
theorem character_zero_module (ξ : ℂ) : Module.character ℂ ℂ (Fin 0 → ℂ) ξ = 0 := by
  rw [character_fin]; simp only [CharP.cast_eq_zero, zero_mul]

/-- `χ(ξ) = 2ξ` on `ℂ²`: the character is linear in `ξ`.
Catalogue: qt-def-character-of-a-representation-2. -/
theorem character_fin_two (ξ : ℂ) : Module.character ℂ ℂ (Fin 2 → ℂ) ξ = 2 * ξ := by
  rw [character_fin]; norm_num

/-- Agreement with Mathlib: over a field `k`, `Module.character` is `Representation.character` of
the action `DistribMulAction.toModuleEnd k M : B →* End_k M` (`B` as a multiplicative monoid).
Catches any other functional of the action.
Catalogue: qt-def-character-of-a-representation-2. -/
theorem character_eq_representation_character {k B M : Type*} [Field k] [Ring B]
    [AddCommGroup M] [Module k M] [Module B M] [SMulCommClass B k M] (ξ : B) :
    Module.character k B M ξ =
      Representation.character (DistribMulAction.toModuleEnd k M : B →* Module.End k M) ξ :=
  rfl

/-- FQ's `T` is Mathlib's `T⁻¹` conjugated by `S`: `T_FQ S = S T⁻¹`.
Catalogue: qt-not-standard-generators-of-sl-2. -/
theorem lowerT_mul_S :
    ModularGroup.lowerT * ModularGroup.S = ModularGroup.S * ModularGroup.T⁻¹ := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S,
    ModularGroup.coe_T_inv]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> rfl

/-- FQ's `S` and `T` generate `SL(2, ℤ)`.
Catalogue: qt-not-standard-generators-of-sl-2. -/
theorem closure_S_lowerT :
    Subgroup.closure {ModularGroup.S, ModularGroup.lowerT} = ⊤ := by
  rw [eq_top_iff, ← SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
  have hS : ModularGroup.S ∈ Subgroup.closure {ModularGroup.S, ModularGroup.lowerT} :=
    Subgroup.subset_closure (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or])
  have hL : ModularGroup.lowerT ∈ Subgroup.closure {ModularGroup.S, ModularGroup.lowerT} :=
    Subgroup.subset_closure (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_true])
  have hT : ModularGroup.T = ModularGroup.S⁻¹ * ModularGroup.lowerT⁻¹ * ModularGroup.S := by
    have h' : ModularGroup.T⁻¹ = ModularGroup.S⁻¹ * (ModularGroup.lowerT * ModularGroup.S) := by
      rw [lowerT_mul_S, inv_mul_cancel_left]
    rw [← inv_inv ModularGroup.T, h']
    group
  rintro x (rfl | rfl)
  · exact hS
  · show ModularGroup.T ∈ Subgroup.closure {ModularGroup.S, ModularGroup.lowerT}
    rw [hT]
    exact mul_mem (mul_mem (inv_mem hS) (inv_mem hL)) hS

/-- Non-instance: FQ's `T = [[1,0],[1,1]]` is not Mathlib's `T = [[1,1],[0,1]]`.
Catalogue: qt-not-standard-generators-of-sl-2. -/
theorem lowerT_ne_T : ModularGroup.lowerT ≠ ModularGroup.T := by
  intro h
  have := congrArg (fun A : SL(2, ℤ) => (A : Matrix (Fin 2) (Fin 2) ℤ) 0 1) h
  exact absurd this (by decide)

section Auxiliary

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]

/-- Over an empty `X`, `C_X(Q)` has one class (every bundle is isomorphic to one). -/
instance uniqueBunRelOfIsEmpty {X : Type} [TopologicalSpace X] [IsEmpty X] (S : Set X)
    (Q : PrincipalBundle.Bun Γ S) : Unique (Quotient (isIsomorphicSetoid (BunRel Γ S Q))) :=
  haveI : IsEmpty S := ⟨fun x => isEmptyElim x.1⟩
  let a : BunRel Γ S Q := CostructuredArrow.mk
    (⟨isoOfIsEmpty _ _⟩ : (restrictFunctor (F := Γ) S).core.obj ⟨ofIsEmpty Γ X⟩ ⟶ Q)
  { default := Quotient.mk _ a
    uniq := fun c => Quotient.inductionOn c fun b => Quotient.sound
      ⟨CostructuredArrow.isoMk (asIso (⟨isoOfIsEmpty b.left.of _⟩ : b.left ⟶ a.left))
        (Subsingleton.elim _ _)⟩ }

/-- Over an empty `X`, the class of `⟨P, θ⟩` has mass `1` (no non-trivial automorphism). -/
theorem isoClassMass_bunRel_of_isEmpty {X : Type} [TopologicalSpace X] [IsEmpty X] (S : Set X)
    (Q : PrincipalBundle.Bun Γ S) (c : Quotient (isIsomorphicSetoid (BunRel Γ S Q))) : isoClassMass c = 1 := by
  have : Subsingleton (Aut c.out) := ⟨fun α β => Iso.ext (CostructuredArrow.hom_ext _ _
    (Subsingleton.elim _ _))⟩
  rw [isoClassMass, autMass, ENat.card_eq_one_iff_unique.2 ⟨uniqueOfSubsingleton 1⟩]
  simp only [ENat.toENNReal_one, inv_one]

/-- Test (FQ (4.16) at `Y = ∅`, `∂Y = ∅`): for the trivial line functor and action `1`,
`Z̃_∅ = 1 ∈ Ẽ(∅) ≅ ℂ` at every bundle `Q` over `S¹ × ∅` (one class, of mass `1`), computed through
the transport of `S¹ ×ˢ ∂Y` to `S¹ × ∂Y`. Catches the zero section.
Catalogue: qt-con-auxiliary-1-1-dimensional-field-theory-from-the-2-1-dimensio. -/
theorem auxiliaryPartitionFunction_empty
    (Q : PrincipalBundle.Bun Γ (AddCircle (1 : ℝ) × (Set.univ : Set Empty))) :
    @Eq ℂ (auxiliaryPartitionFunction (Set.univ : Set Empty) (trivialLineFunctor _)
      (fun _ => (1 : ℂ)) Q) 1 := by
  change @Eq ℂ (twistedRelPartitionFunction
    ((mapBaseFunctor (circleProdHomeomorph (Set.univ : Set Empty))).core ⋙ trivialLineFunctor _)
    (fun _ => (1 : ℂ)) _) 1
  unfold twistedRelPartitionFunction
  rw [tsum_fintype, Fintype.sum_unique, isoClassMass_bunRel_of_isEmpty]
  change ((1 : ℝ≥0∞).toReal : ℂ) • (1 : ℂ) = 1
  rw [ENNReal.toReal_one, Complex.ofReal_one, one_smul]

end Auxiliary

end DijkgraafWitten.ModularFunctorSanity

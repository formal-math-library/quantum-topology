/-
Tensor products of decompositions along a realisation of fusion rules: the coefficients of
tensor products, associators and unitors.
-/
import Mathlib.CategoryTheory.Monoidal.Linear
import Canon.Lemmas.FSymbol.Decomp

namespace FSymbol

open CategoryTheory MonoidalCategory

universe w v u v' u' uS

/-- The index family of the tensor product of two decomposed objects: a copy of `X u` in
`Y ⊗ Z` is a channel `u` of `s ⊗ t` together with a copy of `X s` in `Y` and a copy of
`X t` in `Z`. -/
def tensorIdx {S : Type uS} (N : S → S → S → Prop) (I J : S → Type uS) (u : S) : Type uS :=
  Σ p : {p : S × S // N p.1 p.2 u}, I p.1.1 × J p.1.2

instance tensorIdx.fintype {S : Type uS} [Fintype S] (N : S → S → S → Prop)
    [∀ s t u, Decidable (N s t u)] (I J : S → Type uS) [∀ s, Fintype (I s)] [∀ s, Fintype (J s)]
    (u : S) : Fintype (tensorIdx N I J u) := by
  unfold tensorIdx
  infer_instance

/-- A sum over the index family of a tensor product, of a function that vanishes on the
inadmissible channels, is the sum over all pairs of labels and all pairs of copies. -/
theorem sum_tensorIdx {S : Type uS} [Fintype S] {N : S → S → S → Prop}
    [∀ s t u, Decidable (N s t u)] {I J : S → Type uS} [∀ s, Fintype (I s)] [∀ s, Fintype (J s)]
    {M : Type*} [AddCommMonoid M] (u : S) (G : ∀ s t, I s → J t → M)
    (hG : ∀ s t i j, ¬N s t u → G s t i j = 0) :
    ∑ x : tensorIdx N I J u, G x.1.1.1 x.1.1.2 x.2.1 x.2.2 = ∑ s, ∑ t, ∑ i, ∑ j, G s t i j := by
  unfold tensorIdx
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type]
  rw [← Finset.sum_subtype (Finset.univ.filter fun p : S × S => N p.1 p.2 u)
    (fun x => by simp) (fun p : S × S => ∑ i, ∑ j, G p.1 p.2 i j),
    Finset.sum_filter_of_ne, Fintype.sum_prod_type]
  intro p _ hp
  by_contra hN
  exact hp (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => hG _ _ _ _ hN)

section Tensor

variable {k : Type w} [CommRing k] {S : Type uS} [Fintype S] {N : S → S → S → Prop}
  [∀ s t u, Decidable (N s t u)]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C]
  {R : Realization k C N} {I J K : S → Type uS} [∀ s, Fintype (I s)] [∀ s, Fintype (J s)]
  [∀ s, Fintype (K s)] {Y Z W : C}

namespace Realization.Decomp

/-- The tensor product of two decompositions: the copy of `X u` in `Y ⊗ Z` attached to a
channel `u` of `s ⊗ t`, a copy of `X s` in `Y` and a copy of `X t` in `Z` is included by the
basis vector of the channel followed by the tensor product of the two inclusions. -/
def tensor (d : R.Decomp I Y) (e : R.Decomp J Z) : R.Decomp (tensorIdx N I J) (Y ⊗ Z) where
  ι u x := R.v x.1.1.1 x.1.1.2 u ≫ (d.ι x.1.1.1 x.2.1 ⊗ₘ e.ι x.1.1.2 x.2.2)
  π u x := (d.π x.1.1.1 x.2.1 ⊗ₘ e.π x.1.1.2 x.2.2) ≫ R.w x.1.1.1 x.1.1.2 u
  ι_π u x := by
    rw [Category.assoc, tensorHom_comp_tensorHom_assoc, d.ι_π, e.ι_π, tensorHom_id,
      id_whiskerRight, Category.id_comp, R.v_w _ _ _ x.1.2]
  ι_π_of_ne u x y hxy := by
    obtain ⟨⟨⟨s, t⟩, hN⟩, i, j⟩ := x
    obtain ⟨⟨⟨s', t'⟩, hN'⟩, i', j'⟩ := y
    rw [Category.assoc, tensorHom_comp_tensorHom_assoc]
    by_cases h1 : (⟨s, i⟩ : Σ s, I s) = ⟨s', i'⟩
    · by_cases h2 : (⟨t, j⟩ : Σ t, J t) = ⟨t', j'⟩
      · exfalso
        apply hxy
        obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h1
        obtain rfl := eq_of_heq h
        obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h2
        obtain rfl := eq_of_heq h'
        rfl
      · rw [e.ι_π_of_sigma_ne h2]
        simp
    · rw [d.ι_π_of_sigma_ne h1]
      simp
  sum_π_ι := by
    have key : ∀ u, ∑ x : tensorIdx N I J u,
        ((d.π x.1.1.1 x.2.1 ⊗ₘ e.π x.1.1.2 x.2.2) ≫ R.w x.1.1.1 x.1.1.2 u) ≫
          R.v x.1.1.1 x.1.1.2 u ≫ (d.ι x.1.1.1 x.2.1 ⊗ₘ e.ι x.1.1.2 x.2.2) =
        ∑ s, ∑ t, ∑ i, ∑ j, ((d.π s i ⊗ₘ e.π t j) ≫ R.w s t u) ≫
          R.v s t u ≫ (d.ι s i ⊗ₘ e.ι t j) := fun u =>
      sum_tensorIdx u (fun s t i j => ((d.π s i ⊗ₘ e.π t j) ≫ R.w s t u) ≫
          R.v s t u ≫ (d.ι s i ⊗ₘ e.ι t j)) (fun s t i j hN => by
        rw [R.w_eq_zero s t u hN]
        simp)
    simp only [key]
    rw [Finset.sum_comm]
    have h1 : ∀ s, ∑ u, ∑ t, ∑ i, ∑ j, ((d.π s i ⊗ₘ e.π t j) ≫ R.w s t u) ≫
          R.v s t u ≫ (d.ι s i ⊗ₘ e.ι t j) =
        ∑ i, (d.π s i ≫ d.ι s i) ⊗ₘ 𝟙 Z := by
      intro s
      rw [Finset.sum_comm]
      have h2 : ∀ t, ∑ u, ∑ i, ∑ j, ((d.π s i ⊗ₘ e.π t j) ≫ R.w s t u) ≫
          R.v s t u ≫ (d.ι s i ⊗ₘ e.ι t j) =
          ∑ i, ∑ j, (d.π s i ≫ d.ι s i) ⊗ₘ (e.π t j ≫ e.ι t j) := by
        intro t
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Category.assoc]
        rw [← Preadditive.comp_sum]
        simp only [← Category.assoc (R.w _ _ _)]
        rw [← Preadditive.sum_comp, R.sum_w_v, Category.id_comp, tensorHom_comp_tensorHom]
      simp only [h2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [← tensor_sum]
      rw [e.sum_π_ι]
    simp only [h1, ← sum_tensor]
    rw [d.sum_π_ι, tensorHom_id, id_whiskerRight]

/-- The coefficients of a tensor product of morphisms, before evaluation. -/
theorem entry_tensor {Y₂ Z₂ : C} {I₂ J₂ : S → Type uS} [∀ s, Fintype (I₂ s)]
    [∀ s, Fintype (J₂ s)] (d : R.Decomp I Y) (e : R.Decomp J Z) (d₂ : R.Decomp I₂ Y₂)
    (e₂ : R.Decomp J₂ Z₂) (f : Y ⟶ Z) (g : Y₂ ⟶ Z₂) (u s t : S) (hN : N s t u) (i : I s)
    (j : I₂ t) (s' t' : S) (hN' : N s' t' u) (i' : J s') (j' : J₂ t') :
    (d.tensor d₂).entry (e.tensor e₂) (f ⊗ₘ g) u ⟨⟨(s, t), hN⟩, i, j⟩ ⟨⟨(s', t'), hN'⟩, i', j'⟩ =
      R.coeff u (R.v s t u ≫ ((d.ι s i ≫ f ≫ e.π s' i') ⊗ₘ (d₂.ι t j ≫ g ≫ e₂.π t' j')) ≫
        R.w s' t' u) := by
  simp only [entry, tensor, Category.assoc, tensorHom_comp_tensorHom_assoc]

/-- The coefficients of an associator, before evaluation. -/
theorem entry_associator (d : R.Decomp I Y) (e : R.Decomp J Z) (h : R.Decomp K W)
    (v x₀ u s t : S) (hxu : N x₀ u v) (hst : N s t x₀) (i : I s) (j : J t) (l : K u)
    (s' y₀ t' u' : S) (hsy : N s' y₀ v) (htu : N t' u' y₀) (i' : I s') (j' : J t')
    (l' : K u') :
    ((d.tensor e).tensor h).entry (d.tensor (e.tensor h)) (α_ Y Z W).hom v
        ⟨⟨(x₀, u), hxu⟩, ⟨⟨(s, t), hst⟩, i, j⟩, l⟩
        ⟨⟨(s', y₀), hsy⟩, i', ⟨⟨(t', u'), htu⟩, j', l'⟩⟩ =
      R.coeff v (R.v x₀ u v ≫ R.v s t x₀ ▷ R.X u ≫ (α_ (R.X s) (R.X t) (R.X u)).hom ≫
        ((d.ι s i ≫ d.π s' i') ⊗ₘ ((e.ι t j ≫ e.π t' j') ⊗ₘ (h.ι u l ≫ h.π u' l'))) ≫
        R.X s' ◁ R.w t' u' y₀ ≫ R.w s' y₀ v) := by
  have h1 : (R.v s t x₀ ≫ (d.ι s i ⊗ₘ e.ι t j)) ⊗ₘ h.ι u l =
      R.v s t x₀ ▷ R.X u ≫ ((d.ι s i ⊗ₘ e.ι t j) ⊗ₘ h.ι u l) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  have h2 : d.π s' i' ⊗ₘ ((e.π t' j' ⊗ₘ h.π u' l') ≫ R.w t' u' y₀) =
      (d.π s' i' ⊗ₘ (e.π t' j' ⊗ₘ h.π u' l')) ≫ R.X s' ◁ R.w t' u' y₀ := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  simp only [entry, tensor, Category.assoc]
  rw [h1, h2]
  simp only [Category.assoc]
  rw [associator_naturality_assoc, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom]

end Realization.Decomp

end Tensor

section RelTensor

variable {k : Type w} [CommRing k] {S : Type uS} [Fintype S] {N : S → S → S → Prop}
  [∀ s t u, Decidable (N s t u)]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
  [MonoidalPreadditive C'] [MonoidalLinear k C']
  {R : Realization k C N} {R' : Realization k C' N}
  {I J K : S → Type uS} [∀ s, Fintype (I s)] [∀ s, Fintype (J s)] [∀ s, Fintype (K s)]
  {I₂ J₂ : S → Type uS} [∀ s, Fintype (I₂ s)] [∀ s, Fintype (J₂ s)]
  {Y Z W Y₂ Z₂ : C} {Y' Z' W' Y₂' Z₂' : C'}

omit [∀ s t u, Decidable (N s t u)] in
/-- The coefficient of a tensor product of two endomorphisms between a basis vector and its
dual. -/
theorem Realization.coeff_v_tensor_w (R : Realization k C N) {s t u : S} (hN : N s t u)
    (a : R.X s ⟶ R.X s) (b : R.X t ⟶ R.X t) :
    R.coeff u (R.v s t u ≫ (a ⊗ₘ b) ≫ R.w s t u) = R.coeff s a * R.coeff t b := by
  conv_lhs => rw [R.eq_coeff_smul s a, R.eq_coeff_smul t b]
  simp only [tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp, Linear.smul_comp,
    Linear.comp_smul, R.coeff_smul, R.v_w _ _ _ hN, R.coeff_id, mul_one]
  exact mul_comm _ _

namespace Realization.Decomp

variable {d : R.Decomp I Y} {e : R.Decomp J Z} {d' : R'.Decomp I Y'} {e' : R'.Decomp J Z'}
  {d₂ : R.Decomp I₂ Y₂} {e₂ : R.Decomp J₂ Z₂} {d₂' : R'.Decomp I₂ Y₂'} {e₂' : R'.Decomp J₂ Z₂'}

/-- Tensor products of corresponding morphisms correspond. -/
theorem Rel.tensor {f : Y ⟶ Z} {f' : Y' ⟶ Z'} {g : Y₂ ⟶ Z₂} {g' : Y₂' ⟶ Z₂'}
    (hf : Rel d e d' e' f f') (hg : Rel d₂ e₂ d₂' e₂' g g') :
    Rel (d.tensor d₂) (e.tensor e₂) (d'.tensor d₂') (e'.tensor e₂') (f ⊗ₘ g) (f' ⊗ₘ g') := by
  intro u x y
  obtain ⟨⟨⟨s, t⟩, hN⟩, i, j⟩ := x
  obtain ⟨⟨⟨s', t'⟩, hN'⟩, i', j'⟩ := y
  rw [entry_tensor, entry_tensor]
  by_cases hs : s = s'
  · subst hs
    by_cases ht : t = t'
    · subst ht
      rw [R.coeff_v_tensor_w hN, R'.coeff_v_tensor_w hN]
      exact congrArg₂ (· * ·) (hf s i i') (hg t j j')
    · rw [R.hom_eq_zero t t' ht (d₂.ι t j ≫ g ≫ e₂.π t' j'),
        R'.hom_eq_zero t t' ht (d₂'.ι t j ≫ g' ≫ e₂'.π t' j')]
      simp [R.coeff_zero, R'.coeff_zero]
  · rw [R.hom_eq_zero s s' hs (d.ι s i ≫ f ≫ e.π s' i'),
      R'.hom_eq_zero s s' hs (d'.ι s i ≫ f' ≫ e'.π s' i')]
    simp [R.coeff_zero, R'.coeff_zero]

/-- Right whiskerings of corresponding morphisms correspond. -/
theorem Rel.whiskerRight {f : Y ⟶ Z} {f' : Y' ⟶ Z'} (hf : Rel d e d' e' f f')
    (d₂ : R.Decomp I₂ Y₂) (d₂' : R'.Decomp I₂ Y₂') :
    Rel (d.tensor d₂) (e.tensor d₂) (d'.tensor d₂') (e'.tensor d₂') (f ▷ Y₂) (f' ▷ Y₂') := by
  have h := Rel.tensor hf (Rel.id d₂ d₂')
  rwa [tensorHom_id, tensorHom_id] at h

/-- Left whiskerings of corresponding morphisms correspond. -/
theorem Rel.whiskerLeft (d₂ : R.Decomp I₂ Y₂) (d₂' : R'.Decomp I₂ Y₂') {f : Y ⟶ Z}
    {f' : Y' ⟶ Z'} (hf : Rel d e d' e' f f') :
    Rel (d₂.tensor d) (d₂.tensor e) (d₂'.tensor d') (d₂'.tensor e') (Y₂ ◁ f) (Y₂' ◁ f') := by
  have h := Rel.tensor (Rel.id d₂ d₂') hf
  rwa [id_tensorHom, id_tensorHom] at h

omit [MonoidalLinear k C] [MonoidalLinear k C'] in
/-- The associators of objects with corresponding decompositions correspond, when the two
realisations have the same F-symbols. -/
theorem Rel.associator (hF : R.fSymbol = R'.fSymbol) (d : R.Decomp I Y) (e : R.Decomp J Z)
    (h : R.Decomp K W) (d' : R'.Decomp I Y') (e' : R'.Decomp J Z') (h' : R'.Decomp K W') :
    Rel ((d.tensor e).tensor h) (d.tensor (e.tensor h)) ((d'.tensor e').tensor h')
      (d'.tensor (e'.tensor h')) (α_ Y Z W).hom (α_ Y' Z' W').hom := by
  intro v x y
  obtain ⟨⟨⟨x₀, u⟩, hxu⟩, ⟨⟨⟨s, t⟩, hst⟩, i, j⟩, l⟩ := x
  obtain ⟨⟨⟨s', y₀⟩, hsy⟩, i', ⟨⟨⟨t', u'⟩, htu⟩, j', l'⟩⟩ := y
  rw [entry_associator, entry_associator]
  by_cases h1 : (⟨s, i⟩ : Σ s, I s) = ⟨s', i'⟩
  · by_cases h2 : (⟨t, j⟩ : Σ t, J t) = ⟨t', j'⟩
    · by_cases h3 : (⟨u, l⟩ : Σ u, K u) = ⟨u', l'⟩
      · obtain ⟨rfl, g1⟩ := Sigma.mk.inj_iff.1 h1
        obtain rfl := eq_of_heq g1
        obtain ⟨rfl, g2⟩ := Sigma.mk.inj_iff.1 h2
        obtain rfl := eq_of_heq g2
        obtain ⟨rfl, g3⟩ := Sigma.mk.inj_iff.1 h3
        obtain rfl := eq_of_heq g3
        simp only [d.ι_π, e.ι_π, h.ι_π, d'.ι_π, e'.ι_π, h'.ι_π, tensorHom_id, id_whiskerRight,
          Category.id_comp]
        exact congrFun (congrFun (congrFun (congrFun (congrFun (congrFun hF s) t) u) v) x₀) y₀
      · rw [h.ι_π_of_sigma_ne h3, h'.ι_π_of_sigma_ne h3]
        simp [R.coeff_zero, R'.coeff_zero]
    · rw [e.ι_π_of_sigma_ne h2, e'.ι_π_of_sigma_ne h2]
      simp [R.coeff_zero, R'.coeff_zero]
  · rw [d.ι_π_of_sigma_ne h1, d'.ι_π_of_sigma_ne h1]
    simp [R.coeff_zero, R'.coeff_zero]

end Realization.Decomp

end RelTensor

/-- The index family of a single copy of `X e`. -/
abbrev unitIdx {S : Type uS} (e s : S) : Type uS :=
  {_x : PUnit.{uS + 1} // s = e}

section Single

variable {k : Type w} [CommRing k] {S : Type uS} [Fintype S] [DecidableEq S]
  {N : S → S → S → Prop}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  (R : Realization k C N) {I : S → Type uS} [∀ s, Fintype (I s)] {Y Z : C}

/-- The object `X e` is decomposed by a single copy of itself. -/
def Realization.single (e : S) : R.Decomp (unitIdx e) (R.X e) where
  ι s x := eqToHom (congrArg R.X x.2)
  π s x := eqToHom (congrArg R.X x.2.symm)
  ι_π s x := by simp
  ι_π_of_ne s x y hxy := absurd (Subtype.ext (Subsingleton.elim x.1 y.1)) hxy
  sum_π_ι := by
    rw [Finset.sum_eq_single e]
    · rw [Fintype.sum_eq_single (⟨PUnit.unit, rfl⟩ : unitIdx e e)]
      · simp
      · intro x hx
        exact absurd (Subtype.ext rfl) hx
    · intro s _ hs
      have : IsEmpty (unitIdx e s) := ⟨fun x => hs x.2⟩
      simp
    · intro he
      exact absurd (Finset.mem_univ e) he

variable {R}

/-- A decomposition transported along an isomorphism. -/
def Realization.Decomp.ofIso (d : R.Decomp I Y) (φ : Y ≅ Z) : R.Decomp I Z where
  ι s i := d.ι s i ≫ φ.hom
  π s i := φ.inv ≫ d.π s i
  ι_π s i := by simp [d.ι_π]
  ι_π_of_ne s i j h := by simp [d.ι_π_of_ne s i j h]
  sum_π_ι := by
    simp only [Category.assoc]
    simp only [← Preadditive.comp_sum]
    simp only [← Category.assoc (d.π _ _), ← Preadditive.sum_comp]
    rw [d.sum_π_ι]
    simp

variable (R)

/-- The decomposition of the unit object as a single copy of `X e`. -/
def Realization.unitDecomp (e : S) (ε : 𝟙_ C ≅ R.X e) : R.Decomp (unitIdx e) (𝟙_ C) :=
  (R.single e).ofIso ε.symm

end Single

section RelUnit

variable {k : Type w} [CommRing k] {S : Type uS} [Fintype S] [DecidableEq S]
  {N : S → S → S → Prop} [∀ s t u, Decidable (N s t u)]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C]
  {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
  [MonoidalPreadditive C']
  {R : Realization k C N} {R' : Realization k C' N}
  {I : S → Type uS} [∀ s, Fintype (I s)] {Y : C} {Y' : C'}

namespace Realization.Decomp

/-- The coefficients of a left unitor. -/
theorem entry_leftUnitor {e : S} {ε : 𝟙_ C ≅ R.X e} (hu : R.IsUnital e ε) (d : R.Decomp I Y)
    (s : S) (hN : N e s s) (i j : I s) :
    ((R.unitDecomp e ε).tensor d).entry d (λ_ Y).hom s ⟨⟨(e, s), hN⟩, ⟨PUnit.unit, rfl⟩, i⟩ j =
      R.coeff s (d.ι s i ≫ d.π s j) := by
  have h1 : R.v e s s ≫ (ε.inv ⊗ₘ d.ι s i) ≫ (λ_ Y).hom = d.ι s i := by
    rw [hu.v_left, Category.assoc, whiskerRight_comp_tensorHom_assoc, Iso.hom_inv_id,
      id_tensorHom, leftUnitor_naturality, Iso.inv_hom_id_assoc]
  simp only [entry, tensor, unitDecomp, ofIso, single, eqToHom_refl, Category.id_comp,
    Iso.symm_hom, Category.assoc]
  rw [reassoc_of% h1]

/-- The coefficients of a right unitor. -/
theorem entry_rightUnitor {e : S} {ε : 𝟙_ C ≅ R.X e} (hu : R.IsUnital e ε) (d : R.Decomp I Y)
    (s : S) (hN : N s e s) (i j : I s) :
    (d.tensor (R.unitDecomp e ε)).entry d (ρ_ Y).hom s ⟨⟨(s, e), hN⟩, i, ⟨PUnit.unit, rfl⟩⟩ j =
      R.coeff s (d.ι s i ≫ d.π s j) := by
  have h1 : R.v s e s ≫ (d.ι s i ⊗ₘ ε.inv) ≫ (ρ_ Y).hom = d.ι s i := by
    rw [hu.v_right, Category.assoc, whiskerLeft_comp_tensorHom_assoc, Iso.hom_inv_id,
      tensorHom_id, rightUnitor_naturality, Iso.inv_hom_id_assoc]
  simp only [entry, tensor, unitDecomp, ofIso, single, eqToHom_refl, Category.id_comp,
    Iso.symm_hom, Category.assoc]
  rw [reassoc_of% h1]

/-- The left unitors of objects with corresponding decompositions correspond. -/
theorem Rel.leftUnitor {e : S} {ε : 𝟙_ C ≅ R.X e} {ε' : 𝟙_ C' ≅ R'.X e}
    (hu : R.IsUnital e ε) (hu' : R'.IsUnital e ε') (d : R.Decomp I Y) (d' : R'.Decomp I Y') :
    Rel ((R.unitDecomp e ε).tensor d) d ((R'.unitDecomp e ε').tensor d') d'
      (λ_ Y).hom (λ_ Y').hom := by
  classical
  intro s x j
  obtain ⟨⟨⟨a, b⟩, hN⟩, ⟨⟨⟩, ha⟩, i⟩ := x
  change a = e at ha
  subst ha
  obtain rfl : b = s := (hu.fusion_left b s).1 hN
  rw [entry_leftUnitor hu, entry_leftUnitor hu', d.coeff_ι_π, d'.coeff_ι_π]

/-- The right unitors of objects with corresponding decompositions correspond. -/
theorem Rel.rightUnitor {e : S} {ε : 𝟙_ C ≅ R.X e} {ε' : 𝟙_ C' ≅ R'.X e}
    (hu : R.IsUnital e ε) (hu' : R'.IsUnital e ε') (d : R.Decomp I Y) (d' : R'.Decomp I Y') :
    Rel (d.tensor (R.unitDecomp e ε)) d (d'.tensor (R'.unitDecomp e ε')) d'
      (ρ_ Y).hom (ρ_ Y').hom := by
  classical
  intro s x j
  obtain ⟨⟨⟨a, b⟩, hN⟩, i, ⟨⟨⟩, hb⟩⟩ := x
  change b = e at hb
  subst hb
  obtain rfl : a = s := (hu.fusion_right a s).1 hN
  rw [entry_rightUnitor hu, entry_rightUnitor hu', d.coeff_ι_π, d'.coeff_ι_π]

end Realization.Decomp

end RelUnit

end FSymbol

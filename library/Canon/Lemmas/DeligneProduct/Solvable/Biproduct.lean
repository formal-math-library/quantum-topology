import Canon.Lemmas.DeligneProduct.Solvable.Defs
import Canon.Lemmas.Bimod.Fusion
import Canon.Lemmas.Bimod.ExactModule
import Canon.Lemmas.DeligneProduct.VecUnit
import Canon.Lemmas.DeligneProduct.Solvable.Fusion
import Canon.Lemmas.DeligneProduct.Solvable.Frobenius
import Canon.Lemmas.DeligneProduct.Solvable.HomEquiv

/-!
# Bimodules over the external product of two algebras are sums of external products

For a monoidal functor `T : C × D ⥤ E` that
exhibits `E` as the Deligne product of two fusion categories over an algebraically closed
field, and special Frobenius algebras `B` of `C` and `B'` of `D` whose bimodules form fusion
categories, every bimodule over `T (B, B')` is a finite direct sum of bimodules `T (M, N)`.

* `CategoryTheory.Functor.exists_lift_mapBimod`: a monoidal functor carries free bimodules to
  free bimodules.
* `TensorCat.deligneBimod_free_exists_lift`: the image of the pair of the free bimodules on
  `X` and on `Y` is free on `T (X, Y)`.
* `TensorCat.deligneBimod_exists_eq_smul_id`: the endomorphisms of the image of a pair of
  simple bimodules are the scalars.
* `TensorCat.deligneBimod_exists_iso_of_simple`: a simple bimodule over `T (B, B')` is the
  image of a pair of (simple) bimodules: it receives a non-zero morphism from the image of a
  pair of free bimodules, hence from the image of a pair of their simple summands, which is
  simple.
* `TensorCat.deligneBimod_exists_biproduct`: every bimodule over `T (B, B')` is a finite
  direct sum of images of pairs of bimodules.
-/

universe w v v₁ v₂ u₁ u₂ u₃

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MonObj

namespace CategoryTheory.Functor

variable {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P]
  {E : Type u₂} [Category.{v₂} E] [MonoidalCategory E] (F : P ⥤ E) [F.LaxMonoidal]
  {A₁ A₂ : Mon P}

/-- The extension to the free bimodule of the image of a morphism `g : X ⟶ M` under a lax
monoidal functor is the image of the extension of `g`, up to the comparison of the free
bimodule on the image of `X` with the image of the free bimodule on `X`. -/
theorem freeLift_map_hom {X : P} (M : Bimod A₁ A₂) (g : X ⟶ M.X) :
    (Bimod.freeLift (M := F.mapBimod.obj M) (F.map g)).hom =
      F.obj A₁.X ◁ LaxMonoidal.μ F X A₂.X ≫ LaxMonoidal.μ F A₁.X (X ⊗ A₂.X) ≫
        F.map (A₁.X ◁ (g ▷ A₂.X ≫ M.actRight) ≫ M.actLeft) := by
  change F.obj A₁.X ◁
        (F.map g ▷ F.obj A₂.X ≫ LaxMonoidal.μ F M.X A₂.X ≫ F.map M.actRight) ≫
      LaxMonoidal.μ F A₁.X M.X ≫ F.map M.actLeft =
    F.obj A₁.X ◁ LaxMonoidal.μ F X A₂.X ≫ LaxMonoidal.μ F A₁.X (X ⊗ A₂.X) ≫
      F.map (A₁.X ◁ (g ▷ A₂.X ≫ M.actRight) ≫ M.actLeft)
  rw [LaxMonoidal.μ_natural_left_assoc, ← F.map_comp, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, LaxMonoidal.μ_natural_right_assoc, ← F.map_comp]

/-- A monoidal functor carries the comparison of a free bimodule with a bimodule `M` along
`g : X ⟶ M` to the comparison of the free bimodule on the image of `X` with the image of `M`:
if the extension of `g` to the free bimodule is an isomorphism, so is the extension of the
image of `g`. -/
theorem isIso_freeLift_map_hom (G : P ⥤ E) [G.Monoidal] {X : P} (M : Bimod A₁ A₂)
    (g : X ⟶ M.X) (h : IsIso (Bimod.freeLift g).hom) :
    IsIso (Bimod.freeLift (M := G.mapBimod.obj M) (G.map g)).hom := by
  have : IsIso (A₁.X ◁ (g ▷ A₂.X ≫ M.actRight) ≫ M.actLeft) := h
  have h' : IsIso (G.obj A₁.X ◁ LaxMonoidal.μ G X A₂.X ≫
      LaxMonoidal.μ G A₁.X (X ⊗ A₂.X) ≫
        G.map (A₁.X ◁ (g ▷ A₂.X ≫ M.actRight) ≫ M.actLeft)) := inferInstance
  rw [freeLift_map_hom]
  exact h'

/-- A monoidal functor carries free bimodules to free bimodules: if the bimodule `M` is free
on `X` along `g₀ : X ⟶ M`, then every morphism from the image of `X` to a bimodule `U` over
the images of the algebras extends along the image of `g₀` to a morphism of bimodules from
the image of `M` to `U`. -/
theorem exists_lift_mapBimod (G : P ⥤ E) [G.Monoidal] {X : P} (M : Bimod A₁ A₂)
    (g₀ : X ⟶ M.X) (h : IsIso (Bimod.freeLift g₀).hom)
    (U : Bimod (G.mapMon.obj A₁) (G.mapMon.obj A₂)) (g : G.obj X ⟶ U.X) :
    ∃ f : G.mapBimod.obj M ⟶ U, G.map g₀ ≫ f.hom = g := by
  let φ := Bimod.freeLift (M := G.mapBimod.obj M) (G.map g₀)
  have hiso : IsIso φ.hom := isIso_freeLift_map_hom G M g₀ h
  let ψ := Bimod.isoOfIso (asIso φ.hom) φ.left_act_hom φ.right_act_hom
  have h1 : G.map g₀ = Bimod.freeUnit _ _ _ ≫ φ.hom :=
    (Bimod.freeUnit_freeLift_hom (M := G.mapBimod.obj M) (G.map g₀)).symm
  have h2 : φ.hom ≫ ψ.inv.hom = 𝟙 _ := congrArg Bimod.Hom.hom ψ.hom_inv_id
  have h3 : Bimod.freeUnit _ _ (G.obj X) ≫ φ.hom ≫ ψ.inv.hom ≫ (Bimod.freeLift g).hom =
      g := by
    rw [reassoc_of% h2, Bimod.freeUnit_freeLift_hom]
  exact ⟨ψ.inv ≫ Bimod.freeLift g,
    (congrArg (· ≫ ψ.inv.hom ≫ (Bimod.freeLift g).hom) h1).trans
      ((Category.assoc _ _ _).trans h3)⟩

end CategoryTheory.Functor

namespace TensorCat

section Free

variable {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v} D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v} E] [MonoidalCategory E]
  (T : C × D ⥤ E) [T.Monoidal] (B : Mon C) (B' : Mon D)

/-- The image of a pair of free bimodules is the free bimodule on the image of the pair of
generating objects: every morphism from `T (X, Y)` to the underlying object of a bimodule `U`
over `T (B, B')` extends to a morphism of bimodules from the image of the pair of the free
bimodules on `X` and on `Y` to `U`. -/
theorem deligneBimod_free_exists_lift (X : C) (Y : D) (U : BimodCatB (deligneMon T B B'))
    (g : T.obj (X, Y) ⟶ Bimod.X U) :
    ∃ f : (deligneBimod T B B').obj (Bimod.free B B X, Bimod.free B' B' Y) ⟶ U,
      T.map (Prod.mkHom (Bimod.freeUnit B B X) (Bimod.freeUnit B' B' Y)) ≫ Bimod.Hom.hom f =
        g := by
  have hu : IsIso (Bimod.freeLift (Bimod.freeUnit B B X)).hom := by
    rw [Bimod.freeLift_freeUnit]
    exact inferInstanceAs (IsIso (𝟙 (Bimod.free B B X).X))
  have hu' : IsIso (Bimod.freeLift (Bimod.freeUnit B' B' Y)).hom := by
    rw [Bimod.freeLift_freeUnit]
    exact inferInstanceAs (IsIso (𝟙 (Bimod.free B' B' Y).X))
  exact T.exists_lift_mapBimod (Bimod.prod (Bimod.free B B X) (Bimod.free B' B' Y))
    (Prod.mkHom (Bimod.freeUnit B B X) (Bimod.freeUnit B' B' Y))
    ((isIso_prod_iff C D).2 ⟨hu, hu'⟩) U g

end Free

section Additive

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [MonoidalPreadditive E] (T : C × D ⥤ E) [T.LaxMonoidal] (B : Mon C) (B' : Mon D)

/-- The functor `(M, N) ↦ T (M, N)` on bimodules is additive in the first variable. -/
theorem deligneBimod_map_mkHom_sum_left [MonoidalPreadditive C] (hT : IsDeligneProduct k T)
    {M M' : BimodCatB B} {N N' : BimodCatB B'} {ι : Type*} (s : Finset ι) (f : ι → (M ⟶ M'))
    (g : N ⟶ N') :
    (deligneBimod T B B').map (Prod.mkHom (∑ i ∈ s, f i) g) =
      ∑ i ∈ s, (deligneBimod T B B').map (Prod.mkHom (f i) g) := by
  have : (BimodCatB.forget B).Additive := Bimod.forget_additive (A := B) (B := B)
  have : (BimodCatB.forget (deligneMon T B B')).Additive :=
    Bimod.forget_additive (A := deligneMon T B B') (B := deligneMon T B B')
  have h1 := (BimodCatB.forget B).map_sum f s
  have h2 := (BimodCatB.forget (deligneMon T B B')).map_sum
    (fun i => (deligneBimod T B B').map (Prod.mkHom (f i) g)) s
  refine Bimod.hom_ext _ _ (Eq.trans ?_ h2.symm)
  exact (congrArg (fun x => T.map (Prod.mkHom x (Bimod.Hom.hom g))) h1).trans
    (hT.map_mkHom_sum_left s (fun i => Bimod.Hom.hom (f i)) (Bimod.Hom.hom g))

/-- The functor `(M, N) ↦ T (M, N)` on bimodules is additive in the second variable. -/
theorem deligneBimod_map_mkHom_sum_right [MonoidalPreadditive D] (hT : IsDeligneProduct k T)
    {M M' : BimodCatB B} {N N' : BimodCatB B'} {ι : Type*} (s : Finset ι) (f : M ⟶ M')
    (g : ι → (N ⟶ N')) :
    (deligneBimod T B B').map (Prod.mkHom f (∑ i ∈ s, g i)) =
      ∑ i ∈ s, (deligneBimod T B B').map (Prod.mkHom f (g i)) := by
  have : (BimodCatB.forget B').Additive := Bimod.forget_additive (A := B') (B := B')
  have : (BimodCatB.forget (deligneMon T B B')).Additive :=
    Bimod.forget_additive (A := deligneMon T B B') (B := deligneMon T B B')
  have h1 := (BimodCatB.forget B').map_sum g s
  have h2 := (BimodCatB.forget (deligneMon T B B')).map_sum
    (fun i => (deligneBimod T B B').map (Prod.mkHom f (g i))) s
  refine Bimod.hom_ext _ _ (Eq.trans ?_ h2.symm)
  exact (congrArg (fun x => T.map (Prod.mkHom (Bimod.Hom.hom f) x)) h1).trans
    (hT.map_mkHom_sum_right s (Bimod.Hom.hom f) (fun i => Bimod.Hom.hom (g i)))

end Additive

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D] [HasCoequalizers D]
  [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [MonoidalPreadditive E] [MonoidalLinear k E] [HasCoequalizers E]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  (T : C × D ⥤ E) [T.Monoidal] (B : Mon C) (B' : Mon D)

omit [HasCoequalizers E] [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
open TensorProduct in
/-- The endomorphisms of the image of a pair of simple bimodules are the scalar multiples of
the identity. -/
theorem deligneBimod_exists_eq_smul_id [IsAlgClosed k] [IsFusion k C] [IsFusion k D]
    (hT : IsDeligneProduct k T) (hfB : IsFusion k (BimodCatB B)) (hfB' : IsFusion k (BimodCatB B'))
    {M : BimodCatB B} {N : BimodCatB B'} (hM : Simple M) (hN : Simple N)
    (φ : (deligneBimod T B B').obj (M, N) ⟶ (deligneBimod T B B').obj (M, N)) :
    ∃ c : k, c • 𝟙 ((deligneBimod T B B').obj (M, N)) = φ := by
  obtain ⟨e, he⟩ := deligneBimod_exists_homEquiv T B B' hT M M N N
  have key : ∀ t, ∃ c : k, c • 𝟙 ((deligneBimod T B B').obj (M, N)) = e t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by rw [zero_smul, map_zero]⟩
    | tmul f g =>
      obtain ⟨c₁, rfl⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple k M hM f
      obtain ⟨c₂, rfl⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple k N hN g
      refine ⟨c₁ * c₂, ?_⟩
      rw [TensorProduct.smul_tmul_smul, map_smul, he]
      exact congrArg _ ((deligneBimod T B B').map_id (M, N)).symm
    | add x y hx hy =>
      obtain ⟨c, hc⟩ := hx
      obtain ⟨c', hc'⟩ := hy
      exact ⟨c + c', by rw [map_add, ← hc, ← hc', add_smul]⟩
  obtain ⟨c, hc⟩ := key (e.symm φ)
  exact ⟨c, by rw [hc, e.apply_symm_apply]⟩

omit [HasCoequalizers E] [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- Every simple bimodule over `T (B, B')` is the image of a pair of bimodules. -/
theorem deligneBimod_exists_iso_of_simple [IsAlgClosed k] [IsFusion k C] [IsFusion k D]
    (hT : IsDeligneProduct k T) (hB : IsSpecialFrobenius B.X) (hB' : IsSpecialFrobenius B'.X)
    (hfB : IsFusion k (BimodCatB B)) (hfB' : IsFusion k (BimodCatB B'))
    (U : BimodCatB (deligneMon T B B')) (hU : Simple U) :
    ∃ (M : BimodCatB B) (N : BimodCatB B'),
      Nonempty (U ≅ (deligneBimod T B B').obj (M, N)) := by
  have hE : IsFusion k E := hT.isFusion
  have hA : IsSeparableAlgebra (deligneMon T B B').X :=
    (isSpecialFrobenius_deligneMon T B B' hB hB').isSeparableAlgebra
  have hss : IsSemisimple (BimodCatB (deligneMon T B B')) :=
    Bimod.isSemisimple_of_isSeparableAlgebra k hA hA
  have hfa : IsFiniteAbelian k (BimodCatB (deligneMon T B B')) :=
    Bimod.isFiniteAbelian_of_isSeparableAlgebra k hA hA
  have hker : HasKernels (BimodCatB (deligneMon T B B')) := IsLocallyFinite.hasKernels k _
  -- a non-zero morphism from some `T (X, Y)` to the underlying object of `U`
  obtain ⟨n, X, Y, π, ι, hsum⟩ := hT.exists_sum_comp_eq_id (Bimod.X U)
  have hUX : 𝟙 (Bimod.X U) ≠ 0 := fun h => id_nonzero U (Bimod.hom_ext _ _ h)
  obtain ⟨j, hj⟩ : ∃ j, ι j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hUX (by rw [← hsum]; simp [hcon])
  -- its extension to the image of the pair of the free bimodules on `X j` and `Y j`
  obtain ⟨F₁, F₂, f₀, hf₀⟩ : ∃ (F₁ : BimodCatB B) (F₂ : BimodCatB B')
      (f₀ : (deligneBimod T B B').obj (F₁, F₂) ⟶ U), f₀ ≠ 0 := by
    obtain ⟨f₀, hf⟩ := deligneBimod_free_exists_lift T B B' (X j) (Y j) U (ι j)
    refine ⟨_, _, f₀, fun h => hj ?_⟩
    rw [← hf, h]
    exact comp_zero
  -- the free bimodules are sums of simple bimodules: a pair of simple summands maps to `U`
  obtain ⟨n₁, s₁, q₁, p₁, -, -, hid₁⟩ :=
    IsSemisimpleObject.exists_decomposition_out (exists_bicone_simple k F₁)
  obtain ⟨n₂, s₂, q₂, p₂, -, -, hid₂⟩ :=
    IsSemisimpleObject.exists_decomposition_out (exists_bicone_simple k F₂)
  obtain ⟨a, c, hac⟩ : ∃ a c,
      (deligneBimod T B B').map (Prod.mkHom (q₁ a) (q₂ c)) ≫ f₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hf₀
    have h1 : f₀ = (deligneBimod T B B').map
        (Prod.mkHom (∑ a, p₁ a ≫ q₁ a) (∑ c, p₂ c ≫ q₂ c)) ≫ f₀ := by
      rw [hid₁, hid₂]
      exact (Category.id_comp f₀).symm.trans
        (congrArg (· ≫ f₀) ((deligneBimod T B B').map_id _).symm)
    rw [h1, deligneBimod_map_mkHom_sum_left T B B' hT, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [deligneBimod_map_mkHom_sum_right T B B' hT, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun c _ => ?_
    have h2 : (deligneBimod T B B').map (Prod.mkHom (p₁ a ≫ q₁ a) (p₂ c ≫ q₂ c)) =
        (deligneBimod T B B').map (Prod.mkHom (p₁ a) (p₂ c)) ≫
          (deligneBimod T B B').map (Prod.mkHom (q₁ a) (q₂ c)) :=
      (deligneBimod T B B').map_comp (Prod.mkHom (p₁ a) (p₂ c)) (Prod.mkHom (q₁ a) (q₂ c))
    rw [h2, Category.assoc, hcon a c, comp_zero]
  -- the image of a pair of simple bimodules is simple, so this morphism is an isomorphism
  have hW0 : 𝟙 ((deligneBimod T B B').obj ((s₁ a).out, (s₂ c).out)) ≠ 0 := fun h0 =>
    hac (by rw [← Category.id_comp ((deligneBimod T B B').map _ ≫ f₀), h0, zero_comp])
  have hbij : Function.Bijective
      (algebraMap k (End ((deligneBimod T B B').obj ((s₁ a).out, (s₂ c).out)))) := by
    refine ⟨fun x y hxy => ?_, fun φ => ?_⟩
    · rw [algebraMap_end_apply, algebraMap_end_apply] at hxy
      exact smul_id_injective k hW0 hxy
    · obtain ⟨x, hx⟩ := deligneBimod_exists_eq_smul_id T B B' hT hfB hfB'
        (inferInstance : Simple (s₁ a).out) (inferInstance : Simple (s₂ c).out) φ
      exact ⟨x, (algebraMap_end_apply _ x).trans hx⟩
  have hW : Simple ((deligneBimod T B B').obj ((s₁ a).out, (s₂ c).out)) :=
    simple_of_exists_bicone_simple_of_bijective k (exists_bicone_simple k _) hbij
  have hiso : IsIso ((deligneBimod T B B').map (Prod.mkHom (q₁ a) (q₂ c)) ≫ f₀) :=
    isIso_of_hom_simple hac
  exact ⟨(s₁ a).out, (s₂ c).out,
    ⟨(asIso ((deligneBimod T B B').map (Prod.mkHom (q₁ a) (q₂ c)) ≫ f₀)).symm⟩⟩

omit [HasCoequalizers E] [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- Every bimodule over `T (B, B')` is a finite direct sum of images of pairs of bimodules. -/
theorem deligneBimod_exists_biproduct [IsAlgClosed k] [IsFusion k C] [IsFusion k D]
    (hT : IsDeligneProduct k T) (hB : IsSpecialFrobenius B.X) (hB' : IsSpecialFrobenius B'.X)
    (hfB : IsFusion k (BimodCatB B)) (hfB' : IsFusion k (BimodCatB B'))
    (Z : BimodCatB (deligneMon T B B')) :
    ∃ (n : ℕ) (M : Fin n → BimodCatB B) (N : Fin n → BimodCatB B')
      (b : Bicone fun i => (deligneBimod T B B').obj (M i, N i)),
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ Z) := by
  have hE : IsFusion k E := hT.isFusion
  have hA : IsSeparableAlgebra (deligneMon T B B').X :=
    (isSpecialFrobenius_deligneMon T B B' hB hB').isSeparableAlgebra
  have hss : IsSemisimple (BimodCatB (deligneMon T B B')) :=
    Bimod.isSemisimple_of_isSeparableAlgebra k hA hA
  have hfa : IsFiniteAbelian k (BimodCatB (deligneMon T B B')) :=
    Bimod.isFiniteAbelian_of_isSeparableAlgebra k hA hA
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k Z
  have h := fun i => deligneBimod_exists_iso_of_simple T B B' hT hB hB' hfB hfB' (S i) (hS i)
  choose M N hMN using h
  obtain ⟨b', hb', hpt⟩ := exists_bicone_of_iso (fun i => (hMN i).some) b hb
  exact ⟨n, M, N, b', hb', ⟨eqToIso hpt ≪≫ e.symm⟩⟩

end TensorCat

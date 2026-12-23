/-
The evaluation and the coevaluation restricted along the inclusions of the two factors.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.UnitCells
import Canon.Lemmas.BraidedDualizability.BopDual.Evaluation
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The evaluation and the coevaluation restricted to one factor

Restricted along either inclusion of a factor, the evaluation of a braided tensor category is the
copoint of that factor and the coevaluation is the point: the regular central functor on pairs
restricts to the braiding or to its reverse, and monoidal functors from vector spaces to the
centre are isomorphic.

* `BraidedDualizability.Objects.evaluation_inFst`, `evaluation_inSnd`
* `BraidedDualizability.Objects.coevaluation_inFst`, `coevaluation_inSnd`
-/

open CategoryTheory Limits MonoidalCategory
open Canon.Bridge.PrTensorCells

universe u

namespace BraidedDualizability.Objects

/-- Every object is a coproduct of copies of the unit, whose inclusions span the maps from the
unit. -/
private def UnitGenerates (k : Type u) [Field k] (C : Type*) [Category C] [MonoidalCategory C]
    [Preadditive C] [CategoryTheory.Linear k C] : Prop :=
  ∀ V : C, ∃ (ι : Type u) (e : ι → (𝟙_ C ⟶ V)),
    Nonempty (IsColimit (Cofan.mk V e : Cofan (fun _ : ι => 𝟙_ C))) ∧
    ∀ P : (𝟙_ C ⟶ V) → Prop, (∀ i, P (e i)) → P 0 → (∀ f g, P f → P g → P (f + g)) →
      (∀ (c : k) f, P f → P (c • f)) → ∀ f, P f

private theorem exists_transfer {k : Type u} [Field k] {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [Preadditive C] [Preadditive D] [CategoryTheory.Linear k C]
    [CategoryTheory.Linear k D] (hgen : UnitGenerates k C) (F G : C ⥤ D)
    [F.Additive] [Functor.Linear k F] [G.Additive] [Functor.Linear k G]
    [PreservesColimitsOfSize.{u, u} F]
    (θ : F.obj (𝟙_ C) ⟶ G.obj (𝟙_ C)) (V : C) :
    ∃ a : F.obj V ⟶ G.obj V, ∀ f : 𝟙_ C ⟶ V, F.map f ≫ a = θ ≫ G.map f := by
  obtain ⟨ι, e, ⟨hc⟩, hP⟩ := hgen V
  let s : Cocone (Discrete.functor (fun _ : ι => 𝟙_ C) ⋙ F) :=
    { pt := G.obj V
      ι := Discrete.natTrans (fun j => θ ≫ G.map (e j.as)) }
  obtain ⟨a, ha⟩ : ∃ a : F.obj V ⟶ G.obj V, ∀ i, F.map (e i) ≫ a = θ ≫ G.map (e i) :=
    ⟨(isColimitOfPreserves F hc).desc s, fun i => (isColimitOfPreserves F hc).fac s ⟨i⟩⟩
  have h0 : F.map (0 : 𝟙_ C ⟶ V) ≫ a = θ ≫ G.map (0 : 𝟙_ C ⟶ V) := by simp
  have hadd : ∀ f g : 𝟙_ C ⟶ V, F.map f ≫ a = θ ≫ G.map f → F.map g ≫ a = θ ≫ G.map g →
      F.map (f + g) ≫ a = θ ≫ G.map (f + g) := by
    intro f g hf hg
    rw [F.map_add, G.map_add, Preadditive.add_comp, Preadditive.comp_add, hf, hg]
  have hsmul : ∀ (c : k) (f : 𝟙_ C ⟶ V), F.map f ≫ a = θ ≫ G.map f →
      F.map (c • f) ≫ a = θ ≫ G.map (c • f) := by
    intro c f hf
    simp only [Functor.map_smul, Linear.smul_comp, Linear.comp_smul, hf]
  exact ⟨a, hP (fun f => F.map f ≫ a = θ ≫ G.map f) ha h0 hadd hsmul⟩

private theorem hom_ext_of_unit {k : Type u} [Field k] {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [Preadditive C] [CategoryTheory.Linear k C]
    (hgen : UnitGenerates k C) (F : C ⥤ D) [PreservesColimitsOfSize.{u, u} F] {V : C} {Z : D}
    (a b : F.obj V ⟶ Z) (h : ∀ f : 𝟙_ C ⟶ V, F.map f ≫ a = F.map f ≫ b) : a = b := by
  obtain ⟨ι, e, ⟨hc⟩, -⟩ := hgen V
  exact (isColimitOfPreserves F hc).hom_ext (fun j => h (e j.as))

open Functor.LaxMonoidal (ε μ) in
private theorem map_pure {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [MonoidalCategory D] (H : C ⥤ D) [H.LaxMonoidal] {V W : C}
    (v : 𝟙_ C ⟶ V) (w : 𝟙_ C ⟶ W) :
    H.map ((λ_ (𝟙_ C)).inv ≫ (v ⊗ₘ w)) =
      (λ_ (H.obj (𝟙_ C))).inv ≫ ε H ▷ H.obj (𝟙_ C) ≫ (H.map v ⊗ₘ H.map w) ≫ μ H V W := by
  rw [H.map_comp, ← Functor.LaxMonoidal.left_unitality_inv, Functor.LaxMonoidal.μ_natural]
  simp only [Category.assoc]

open Functor.LaxMonoidal (ε μ) in
open Functor.OplaxMonoidal (δ) in
private theorem exists_monoidal_natIso_aux {k : Type u} [Field k] {C D : Type*} [Category C]
    [Category D] [MonoidalCategory C] [MonoidalCategory D] [Preadditive C] [Preadditive D]
    [CategoryTheory.Linear k C] [CategoryTheory.Linear k D] (hgen : UnitGenerates k C)
    (hten : ∀ (V W : C) (P : (𝟙_ C ⟶ V ⊗ W) → Prop),
      (∀ (v : 𝟙_ C ⟶ V) (w : 𝟙_ C ⟶ W), P ((λ_ (𝟙_ C)).inv ≫ (v ⊗ₘ w))) → P 0 →
      (∀ f g, P f → P g → P (f + g)) → ∀ f, P f)
    (F G : C ⥤ D) [F.Monoidal] [G.Monoidal]
    [F.Additive] [Functor.Linear k F] [PreservesColimitsOfSize.{u, u} F]
    [G.Additive] [Functor.Linear k G] [PreservesColimitsOfSize.{u, u} G] :
    ∃ r : F ≅ G, NatTrans.IsMonoidal r.hom := by
  obtain ⟨θ, hθ⟩ : ∃ θ : F.obj (𝟙_ C) ≅ G.obj (𝟙_ C), ε F ≫ θ.hom = ε G :=
    ⟨(Functor.Monoidal.εIso F).symm ≪≫ Functor.Monoidal.εIso G, by
      exact (Functor.Monoidal.εIso F).hom_inv_id_assoc _⟩
  choose a ha using exists_transfer hgen F G θ.hom
  choose b hb using exists_transfer hgen G F θ.inv
  have hab : ∀ V, a V ≫ b V = 𝟙 (F.obj V) := by
    intro V
    refine hom_ext_of_unit hgen F _ _ (fun f => ?_)
    rw [← Category.assoc, ha, Category.assoc, hb, Iso.hom_inv_id_assoc, Category.comp_id]
  have hba : ∀ V, b V ≫ a V = 𝟙 (G.obj V) := by
    intro V
    refine hom_ext_of_unit hgen G _ _ (fun f => ?_)
    rw [← Category.assoc, hb, Category.assoc, ha, Iso.inv_hom_id_assoc, Category.comp_id]
  have hnat : ∀ (V W : C) (g : V ⟶ W), F.map g ≫ a W = a V ≫ G.map g := by
    intro V W g
    refine hom_ext_of_unit hgen F _ _ (fun f => ?_)
    have h1 := ha W (f ≫ g)
    have h2 := ha V f
    rw [F.map_comp, G.map_comp, Category.assoc] at h1
    rw [h1, ← Category.assoc (F.map f) (a V) (G.map g), h2, Category.assoc]
  have hunit : ε F ≫ a (𝟙_ C) = ε G := by
    have h1 := ha (𝟙_ C) (𝟙 _)
    rw [F.map_id, G.map_id, Category.id_comp, Category.comp_id] at h1
    rw [h1, hθ]
  have e1 : ε F ▷ F.obj (𝟙_ C) ≫ (θ.hom ⊗ₘ θ.hom) =
      𝟙_ D ◁ θ.hom ≫ ε G ▷ G.obj (𝟙_ C) := by
    rw [MonoidalCategory.whisker_exchange, MonoidalCategory.tensorHom_def, ← Category.assoc,
      ← MonoidalCategory.comp_whiskerRight, hθ]
  have hθ2 : (λ_ (F.obj (𝟙_ C))).inv ≫ ε F ▷ F.obj (𝟙_ C) ≫ (θ.hom ⊗ₘ θ.hom) =
      θ.hom ≫ (λ_ (G.obj (𝟙_ C))).inv ≫ ε G ▷ G.obj (𝟙_ C) := by
    rw [e1]
    simp only [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality]
  have htensor : ∀ V W : C, μ F V W ≫ a (V ⊗ W) = (a V ⊗ₘ a W) ≫ μ G V W := by
    intro V W
    have hX : a (V ⊗ W) = δ F V W ≫ (a V ⊗ₘ a W) ≫ μ G V W := by
      refine hom_ext_of_unit hgen F _ _ (hten V W
        (fun f => F.map f ≫ a (V ⊗ W) = F.map f ≫ δ F V W ≫ (a V ⊗ₘ a W) ≫ μ G V W)
        (fun v w => ?_) ?_ (fun f g hf hg => ?_))
      · have e2 : (F.map v ⊗ₘ F.map w) ≫ (a V ⊗ₘ a W) =
            (θ.hom ⊗ₘ θ.hom) ≫ (G.map v ⊗ₘ G.map w) := by
          rw [MonoidalCategory.tensorHom_comp_tensorHom,
            MonoidalCategory.tensorHom_comp_tensorHom, ha, ha]
        calc F.map ((λ_ (𝟙_ C)).inv ≫ (v ⊗ₘ w)) ≫ a (V ⊗ W)
            = θ.hom ≫ G.map ((λ_ (𝟙_ C)).inv ≫ (v ⊗ₘ w)) := ha _ _
          _ = θ.hom ≫ (λ_ (G.obj (𝟙_ C))).inv ≫ ε G ▷ G.obj (𝟙_ C) ≫
                (G.map v ⊗ₘ G.map w) ≫ μ G V W := by rw [map_pure G v w]
          _ = (θ.hom ≫ (λ_ (G.obj (𝟙_ C))).inv ≫ ε G ▷ G.obj (𝟙_ C)) ≫
                (G.map v ⊗ₘ G.map w) ≫ μ G V W := by simp only [Category.assoc]
          _ = ((λ_ (F.obj (𝟙_ C))).inv ≫ ε F ▷ F.obj (𝟙_ C) ≫ (θ.hom ⊗ₘ θ.hom)) ≫
                (G.map v ⊗ₘ G.map w) ≫ μ G V W := by rw [hθ2]
          _ = (λ_ (F.obj (𝟙_ C))).inv ≫ ε F ▷ F.obj (𝟙_ C) ≫
                ((θ.hom ⊗ₘ θ.hom) ≫ (G.map v ⊗ₘ G.map w)) ≫ μ G V W := by
              simp only [Category.assoc]
          _ = (λ_ (F.obj (𝟙_ C))).inv ≫ ε F ▷ F.obj (𝟙_ C) ≫
                ((F.map v ⊗ₘ F.map w) ≫ (a V ⊗ₘ a W)) ≫ μ G V W := by rw [e2]
          _ = F.map ((λ_ (𝟙_ C)).inv ≫ (v ⊗ₘ w)) ≫ δ F V W ≫ (a V ⊗ₘ a W) ≫ μ G V W := by
              rw [map_pure F v w]
              simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
      · simp
      · have hf' : F.map f ≫ a (V ⊗ W) = F.map f ≫ δ F V W ≫ (a V ⊗ₘ a W) ≫ μ G V W := hf
        have hg' : F.map g ≫ a (V ⊗ W) = F.map g ≫ δ F V W ≫ (a V ⊗ₘ a W) ≫ μ G V W := hg
        change F.map (f + g) ≫ a (V ⊗ W) =
          F.map (f + g) ≫ δ F V W ≫ (a V ⊗ₘ a W) ≫ μ G V W
        rw [F.map_add, Preadditive.add_comp, Preadditive.add_comp, hf', hg']
    rw [hX, Functor.Monoidal.μ_δ_assoc]
  refine ⟨NatIso.ofComponents (fun V => ⟨a V, b V, hab V, hba V⟩) (fun g => hnat _ _ g), ?_⟩
  exact { unit := hunit, tensor := fun V W => htensor V W }

/-- The map from the ground field picking out a vector. -/
private abbrev vectPt {k : Type u} [Field k] (V : ModuleCat.{u} k) (x : V) :
    ModuleCat.of k k ⟶ V :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton k V x)

private theorem vectPt_one {k : Type u} [Field k] {V : ModuleCat.{u} k}
    (f : ModuleCat.of k k ⟶ V) : vectPt V (f.hom (1 : k)) = f := by
  apply ModuleCat.hom_ext
  exact LinearMap.ext_ring (one_smul k (f.hom (1 : k)))

private theorem vectPt_zero {k : Type u} [Field k] (V : ModuleCat.{u} k) :
    vectPt V (0 : V) = 0 := by
  have h : LinearMap.toSpanSingleton k V (0 : V) = 0 := by
    ext
    simp
  exact congrArg (fun l : k →ₗ[k] V => (ModuleCat.ofHom l : ModuleCat.of k k ⟶ V)) h

private theorem vectPt_add {k : Type u} [Field k] (V : ModuleCat.{u} k) (x y : V) :
    vectPt V (x + y) = vectPt V x + vectPt V y := by
  have h : LinearMap.toSpanSingleton k V (x + y) =
      LinearMap.toSpanSingleton k V x + LinearMap.toSpanSingleton k V y := by
    ext
    simp
  exact congrArg (fun l : k →ₗ[k] V => (ModuleCat.ofHom l : ModuleCat.of k k ⟶ V)) h

private theorem vectPt_smul {k : Type u} [Field k] (V : ModuleCat.{u} k) (c : k) (x : V) :
    vectPt V (c • x) = c • vectPt V x := by
  have h : LinearMap.toSpanSingleton k V (c • x) = c • LinearMap.toSpanSingleton k V x := by
    ext
    simp
  exact congrArg (fun l : k →ₗ[k] V => (ModuleCat.ofHom l : ModuleCat.of k k ⟶ V)) h

private theorem unitGenerates_vect (k : Type u) [Field k] :
    UnitGenerates k (ModuleCat.{u} k) := by
  intro V
  obtain ⟨ι, ⟨b⟩⟩ : ∃ ι : Type u, Nonempty (Module.Basis ι k V) :=
    ⟨_, ⟨Module.Basis.ofVectorSpace k V⟩⟩
  have hdesc : ∀ (Z : ModuleCat.{u} k) (g : ι → (ModuleCat.of k k ⟶ Z)),
      ∃ a : V ⟶ Z, ∀ i, vectPt V (b i) ≫ a = g i := by
    intro Z g
    refine ⟨ModuleCat.ofHom (b.constr k (fun i => (g i).hom (1 : k))), fun i =>
      ModuleCat.hom_ext (LinearMap.ext_ring ?_)⟩
    change b.constr k (fun i => (g i).hom (1 : k)) ((1 : k) • b i) = (g i).hom (1 : k)
    rw [one_smul]
    exact b.constr_basis k _ i
  have huniq : ∀ (Z : ModuleCat.{u} k) (a a' : V ⟶ Z),
      (∀ i, vectPt V (b i) ≫ a = vectPt V (b i) ≫ a') → a = a' := by
    intro Z a a' h
    apply ModuleCat.hom_ext
    apply b.ext
    intro i
    have h1 := congrArg (fun f : ModuleCat.of k k ⟶ Z => f.hom (1 : k)) (h i)
    change a.hom ((1 : k) • b i) = a'.hom ((1 : k) • b i) at h1
    rw [one_smul] at h1
    exact h1
  choose desc hd using hdesc
  refine ⟨ι, fun i => vectPt V (b i), ⟨?_⟩, ?_⟩
  · exact
      { desc := fun s => desc s.pt (fun i => s.ι.app ⟨i⟩)
        fac := fun s j => hd s.pt (fun i => s.ι.app ⟨i⟩) j.as
        uniq := fun s m hm => huniq s.pt m _ (fun i =>
          (hm ⟨i⟩).trans (hd s.pt (fun i => s.ι.app ⟨i⟩) i).symm) }
  · intro P he h0 hadd hsmul f
    have key : ∀ x : V, P (vectPt V x) := by
      intro x
      refine Submodule.span_induction (p := fun x _ => P (vectPt V x)) ?_ ?_ ?_ ?_
        (b.mem_span x)
      · rintro _ ⟨i, rfl⟩
        exact he i
      · exact (congrArg P (vectPt_zero V)).mpr h0
      · intro x y _ _ hx hy
        exact (congrArg P (vectPt_add V x y)).mpr (hadd _ _ hx hy)
      · intro c x _ hx
        exact (congrArg P (vectPt_smul V c x)).mpr (hsmul c _ hx)
    exact (congrArg P (vectPt_one f)).mp (key _)

/-- Cocontinuous linear monoidal functors from vector spaces are monoidally isomorphic. -/
private theorem exists_monoidal_natIso_vect {k : Type u} [Field k] {D : Type*} {_ : Category D}
    {_ : MonoidalCategory D} {_ : Preadditive D} {_ : CategoryTheory.Linear k D}
    (F G : ModuleCat.{u} k ⥤ D) (_ : F.Monoidal) (_ : G.Monoidal)
    (_ : F.Additive) (_ : Functor.Linear k F) (_ : PreservesColimitsOfSize.{u, u} F)
    (_ : G.Additive) (_ : Functor.Linear k G) (_ : PreservesColimitsOfSize.{u, u} G) :
    ∃ r : F ≅ G, NatTrans.IsMonoidal r.hom := by
  refine exists_monoidal_natIso_aux (unitGenerates_vect k) ?_ F G
  intro V W P hpure h0 hadd f
  have key : ∀ t : TensorProduct k V W,
      P (vectPt (ModuleCat.of k (TensorProduct k V W)) t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact (congrArg P (vectPt_zero (ModuleCat.of k (TensorProduct k V W)))).mpr h0
    | tmul v w =>
      have h : (TensorProduct.map (LinearMap.toSpanSingleton k V v)
          (LinearMap.toSpanSingleton k W w)) ∘ₗ (TensorProduct.lid k k).symm.toLinearMap =
          LinearMap.toSpanSingleton k (TensorProduct k V W) (TensorProduct.tmul k v w) := by
        ext
        simp
      refine Eq.mp (congrArg P ?_) (hpure (vectPt V v) (vectPt W w))
      exact congrArg (fun l : k →ₗ[k] TensorProduct k V W =>
        (ModuleCat.ofHom l : ModuleCat.of k k ⟶ ModuleCat.of k (TensorProduct k V W))) h
    | add x y hx hy =>
      exact (congrArg P (vectPt_add (ModuleCat.of k (TensorProduct k V W)) x y)).mpr
        (hadd _ _ hx hy)
  exact (congrArg P (vectPt_one f)).mp (key _)

private theorem halfBraiding_comm_aux {C : Type*} [Category C] [MonoidalCategory C]
    {A B A' B' U : C} {x : A ⟶ B} {y : A' ⟶ B'} {t : A ⟶ A'} {s : B ⟶ B'}
    {βA : A ⊗ U ⟶ U ⊗ A} {βB : B ⊗ U ⟶ U ⊗ B} {βA' : A' ⊗ U ⟶ U ⊗ A'}
    {βB' : B' ⊗ U ⟶ U ⊗ B'} (n : x ≫ s = t ≫ y) (hx : x ▷ U ≫ βB = βA ≫ U ◁ x)
    (hy : y ▷ U ≫ βB' = βA' ≫ U ◁ y) (ht : t ▷ U ≫ βA' = βA ≫ U ◁ t) :
    x ▷ U ≫ s ▷ U ≫ βB' = x ▷ U ≫ βB ≫ U ◁ s := by
  calc x ▷ U ≫ s ▷ U ≫ βB'
      = (x ≫ s) ▷ U ≫ βB' := by rw [MonoidalCategory.comp_whiskerRight, Category.assoc]
    _ = t ▷ U ≫ y ▷ U ≫ βB' := by rw [n, MonoidalCategory.comp_whiskerRight, Category.assoc]
    _ = (t ▷ U ≫ βA') ≫ U ◁ y := by rw [hy, Category.assoc]
    _ = βA ≫ U ◁ (t ≫ y) := by rw [ht, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (βA ≫ U ◁ x) ≫ U ◁ s := by
        rw [← n, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = x ▷ U ≫ βB ≫ U ◁ s := by rw [← hx, Category.assoc]

open Functor.LaxMonoidal (ε μ) in
/-- Monoidal functors from vector spaces to a centre whose underlying functors are cocontinuous
and linear are monoidally isomorphic. -/
private theorem exists_monoidal_natIso_center {k : Type u} [Field k] {C : Type*}
    {_ : Category C} {_ : MonoidalCategory C} {_ : Preadditive C} {_ : CategoryTheory.Linear k C}
    (F G : ModuleCat.{u} k ⥤ Center C) (_ : F.Monoidal) (_ : G.Monoidal)
    (hF₁ : (F ⋙ Center.forget C).Additive) (hF₂ : Functor.Linear k (F ⋙ Center.forget C))
    (hF₃ : PreservesColimitsOfSize.{u, u} (F ⋙ Center.forget C))
    (hG₁ : (G ⋙ Center.forget C).Additive) (hG₂ : Functor.Linear k (G ⋙ Center.forget C))
    (hG₃ : PreservesColimitsOfSize.{u, u} (G ⋙ Center.forget C))
    (hC : ∀ U : C, PreservesColimitsOfSize.{u, u} (tensorRight U)) :
    ∃ r : F ≅ G, NatTrans.IsMonoidal r.hom := by
  obtain ⟨r, hr⟩ := exists_monoidal_natIso_vect (k := k) (F ⋙ Center.forget C)
    (G ⋙ Center.forget C) (inferInstance : (F ⋙ Center.forget C).Monoidal)
    (inferInstance : (G ⋙ Center.forget C).Monoidal) hF₁ hF₂ hF₃ hG₁ hG₂ hG₃
  have aux₁ : ∀ {X Y Z : C} (m : X ⟶ Y) (s : Y ⟶ Z) (n : X ⟶ Z),
      (𝟙 X ≫ m) ≫ s = 𝟙 X ≫ n → m ≫ s = n := by
    intro X Y Z m s n h
    simpa only [Category.id_comp] using h
  have aux₂ : ∀ {X Y Z W : C} (m : X ⟶ Y) (s : Y ⟶ Z) (b : X ⟶ W) (n : W ⟶ Z),
      (𝟙 X ≫ m) ≫ s = b ≫ 𝟙 W ≫ n → m ≫ s = b ≫ n := by
    intro X Y Z W m s b n h
    simpa only [Category.id_comp] using h
  obtain ⟨a, hiso, hnat, hunit, htensor⟩ : ∃ a : ∀ V, (F.obj V).1 ⟶ (G.obj V).1,
      (∀ V, IsIso (a V)) ∧
      (∀ (V W : ModuleCat.{u} k) (g : V ⟶ W), (F.map g).f ≫ a W = a V ≫ (G.map g).f) ∧
      ((ε F).f ≫ a (𝟙_ (ModuleCat.{u} k)) = (ε G).f) ∧
      ∀ V W : ModuleCat.{u} k,
        (μ F V W).f ≫ a (V ⊗ W) = (a V ⊗ₘ a W) ≫ (μ G V W).f := by
    refine ⟨fun V => r.hom.app V, fun V => ?_, fun V W g => r.hom.naturality g, ?_,
      fun V W => ?_⟩
    · exact (inferInstance : IsIso (r.hom.app V))
    · exact aux₁ (ε F).f (r.hom.app (𝟙_ (ModuleCat.{u} k))) (ε G).f hr.unit
    · exact aux₂ (μ F V W).f (r.hom.app (V ⊗ W)) (r.hom.app V ⊗ₘ r.hom.app W) (μ G V W).f
        (hr.tensor V W)
  obtain ⟨τ, hτ⟩ : ∃ τ : F.obj (𝟙_ (ModuleCat.{u} k)) ⟶ G.obj (𝟙_ (ModuleCat.{u} k)),
      τ.f = a (𝟙_ (ModuleCat.{u} k)) := by
    refine ⟨(Functor.Monoidal.εIso F).inv ≫ ε G, ?_⟩
    have h1 : (Functor.Monoidal.εIso F).inv.f ≫ (ε F).f =
        𝟙 (F.obj (𝟙_ (ModuleCat.{u} k))).1 :=
      congrArg (fun t : F.obj (𝟙_ (ModuleCat.{u} k)) ⟶ F.obj (𝟙_ (ModuleCat.{u} k)) => t.f)
        (Functor.Monoidal.εIso F).inv_hom_id
    change (Functor.Monoidal.εIso F).inv.f ≫ (ε G).f = a (𝟙_ (ModuleCat.{u} k))
    rw [← hunit, ← Category.assoc, h1, Category.id_comp]
  have hcomm : ∀ (V : ModuleCat.{u} k) (U : C),
      a V ▷ U ≫ ((G.obj V).2.β U).hom = ((F.obj V).2.β U).hom ≫ U ◁ a V := by
    intro V U
    have hU := hC U
    have ht : a (𝟙_ (ModuleCat.{u} k)) ▷ U ≫ ((G.obj (𝟙_ (ModuleCat.{u} k))).2.β U).hom =
        ((F.obj (𝟙_ (ModuleCat.{u} k))).2.β U).hom ≫ U ◁ a (𝟙_ (ModuleCat.{u} k)) := by
      rw [← hτ]
      exact Center.Hom.comm τ U
    refine hom_ext_of_unit (unitGenerates_vect k) ((F ⋙ Center.forget C) ⋙ tensorRight U)
      (V := V) _ _ (fun f => ?_)
    exact halfBraiding_comm_aux (hnat _ _ f) (Center.Hom.comm (F.map f) U)
      (Center.Hom.comm (G.map f) U) ht
  let c : ∀ V, F.obj V ⟶ G.obj V := fun V => Center.Hom.mk (a V) (hcomm V)
  have hc : ∀ V, IsIso (c V).f := fun V => hiso V
  have hn : ∀ (V W : ModuleCat.{u} k) (g : V ⟶ W), F.map g ≫ c W = c V ≫ G.map g := by
    intro V W g
    apply Center.ext
    exact hnat V W g
  have hu : ε F ≫ c (𝟙_ (ModuleCat.{u} k)) = ε G := by
    apply Center.ext
    exact hunit
  have ht : ∀ V W : ModuleCat.{u} k, μ F V W ≫ c (V ⊗ W) = (c V ⊗ₘ c W) ≫ μ G V W := by
    intro V W
    apply Center.ext
    exact htensor V W
  refine ⟨NatIso.ofComponents (fun V => Center.isoMk (c V)) (fun g => hn _ _ g), ?_⟩
  exact { unit := hu, tensor := fun V W => ht V W }

open PrTensor

attribute [local instance] brBraided PrTensor.sectLMonoidal PrTensor.sectRMonoidal
  regularPairsMonoidal hasCoproducts monoidalPreadditive monoidalLinear
  preservesColimits_tensorRight

/-- A composite of monoidal isomorphisms is monoidal, the monoidal structures being given by
unification. -/
theorem isMonoidal_trans {C D : Type*} {_ : Category C} {_ : MonoidalCategory C} {_ : Category D}
    {_ : MonoidalCategory D} {F G H : C ⥤ D} {_ : F.LaxMonoidal} {_ : G.LaxMonoidal}
    {_ : H.LaxMonoidal} (e : F ≅ G) (e' : G ≅ H) (he : NatTrans.IsMonoidal e.hom)
    (he' : NatTrans.IsMonoidal e'.hom) : NatTrans.IsMonoidal (e ≪≫ e').hom :=
  NatTrans.IsMonoidal.comp e.hom e'.hom

variable {k : Type u} [Field k] {X P : PrTensor.BrTensCat k}

/-- Tensoring on the right in a braided tensor category is cocontinuous. -/
private theorem tensorRight_cocontinuous (A : PrTensor.BrTensCat k) (U : A.carrier) :
    PreservesColimitsOfSize.{u, u} (tensorRight U) := by
  infer_instance

/-- The evaluation restricted to the first factor is the copoint. -/
theorem evaluation_inFst (π : PrTensor.BrTensCat.Product X X.bop P) :
    Nonempty (CentralStructureIso
      (restrictSource (alg (evaluation π)) (inFst π) (isCocontinuousLinear_inFst π)).central
      (copoint X).central) := by
  obtain ⟨hadd, hlin, hcol⟩ := (scalarFunctor X).isCocontinuousLinear
  obtain ⟨r, hr⟩ := exists_monoidal_natIso_center (k := k) (scalarFunctor X).functor
    (copoint X).central.right (scalarFunctor X).monoidal (copoint X).central.rightMonoidal
    hadd hlin hcol
    (copoint X).central.right_additive (copoint X).central.right_linear
    (copoint X).central.right_preservesColimits (tensorRight_cocontinuous X)
  have h₄ := PrTensorLemmas.isMonoidal_sectRCompProdCompTensorIso (regularExtension π).functor
    (scalarFunctor X).functor rfl (fun _ _ => rfl)
  have h₃ := PrTensorLemmas.isMonoidal_sectLCompProdCompTensorIso (Center.ofBraided X.carrier)
    (@Center.ofBraided X.carrier _ _ (reverseBraiding X.carrier)) rfl (fun _ _ => rfl)
  have he := isMonoidal_evaluationIso π
  let l₁ := Functor.associator (Prod.sectL X.carrier (𝟙_ X.bop.carrier)) π.functor
    (evaluation π).left
  let l₂ := Functor.isoWhiskerLeft (Prod.sectL X.carrier (𝟙_ X.bop.carrier)) (evaluationIso π)
  let l₃ := PrTensorLemmas.sectLCompProdCompTensorIso (Center.ofBraided X.carrier)
    (@Center.ofBraided X.carrier _ _ (reverseBraiding X.carrier))
  let r₁ := PrTensorLemmas.sectRCompProdCompTensorIso (regularExtension π).functor
    (scalarFunctor X).functor
  have h₁ : NatTrans.IsMonoidal l₁.hom := inferInstance
  have h₂ : NatTrans.IsMonoidal l₂.hom := inferInstanceAs
    (NatTrans.IsMonoidal (Functor.whiskerLeft _ (evaluationIso π).hom))
  exact ⟨{
    leftIso := l₁ ≪≫ l₂ ≪≫ l₃
    leftIso_isMonoidal := isMonoidal_trans l₁ (l₂ ≪≫ l₃) h₁ (isMonoidal_trans l₂ l₃ h₂ h₃)
    rightIso := r₁ ≪≫ r
    rightIso_isMonoidal := isMonoidal_trans r₁ r h₄ hr }⟩

/-- The evaluation restricted to the second factor is the copoint of the reverse. -/
theorem evaluation_inSnd (π : PrTensor.BrTensCat.Product X X.bop P) :
    Nonempty (CentralStructureIso
      (restrictSource (alg (evaluation π)) (inSnd π) (isCocontinuousLinear_inSnd π)).central
      (copoint X.bop).central) := by
  obtain ⟨hadd, hlin, hcol⟩ := (scalarFunctor X).isCocontinuousLinear
  obtain ⟨r, hr⟩ := exists_monoidal_natIso_center (k := k) (scalarFunctor X).functor
    (copoint X.bop).central.right (scalarFunctor X).monoidal
    (copoint X.bop).central.rightMonoidal
    hadd hlin hcol
    (copoint X.bop).central.right_additive (copoint X.bop).central.right_linear
    (copoint X.bop).central.right_preservesColimits (tensorRight_cocontinuous X)
  have h₄ := PrTensorLemmas.isMonoidal_sectRCompProdCompTensorIso (regularExtension π).functor
    (scalarFunctor X).functor rfl (fun _ _ => rfl)
  have h₃ := PrTensorLemmas.isMonoidal_sectRCompProdCompTensorIso (Center.ofBraided X.carrier)
    (@Center.ofBraided X.carrier _ _ (reverseBraiding X.carrier)) rfl (fun _ _ => rfl)
  have he := isMonoidal_evaluationIso π
  let l₁ := Functor.associator (Prod.sectR (𝟙_ X.carrier) X.bop.carrier) π.functor
    (evaluation π).left
  let l₂ := Functor.isoWhiskerLeft (Prod.sectR (𝟙_ X.carrier) X.bop.carrier) (evaluationIso π)
  let l₃ := PrTensorLemmas.sectRCompProdCompTensorIso (Center.ofBraided X.carrier)
    (@Center.ofBraided X.carrier _ _ (reverseBraiding X.carrier))
  let r₁ := PrTensorLemmas.sectRCompProdCompTensorIso (regularExtension π).functor
    (scalarFunctor X).functor
  have h₁ : NatTrans.IsMonoidal l₁.hom := inferInstance
  have h₂ : NatTrans.IsMonoidal l₂.hom := inferInstanceAs
    (NatTrans.IsMonoidal (Functor.whiskerLeft _ (evaluationIso π).hom))
  exact ⟨{
    leftIso := l₁ ≪≫ l₂ ≪≫ l₃
    leftIso_isMonoidal := isMonoidal_trans l₁ (l₂ ≪≫ l₃) h₁ (isMonoidal_trans l₂ l₃ h₂ h₃)
    rightIso := r₁ ≪≫ r
    rightIso_isMonoidal := isMonoidal_trans r₁ r h₄ hr }⟩

/-- The coevaluation restricted to the first factor is the point of the reverse. -/
theorem coevaluation_inFst (ρ : PrTensor.BrTensCat.Product X.bop X P) :
    Nonempty (CentralStructureIso
      (restrictTarget (alg (coevaluation ρ)) (inFst ρ) (isCocontinuousLinear_inFst ρ)).central
      (point X.bop).central) := by
  obtain ⟨hadd, hlin, hcol⟩ := (scalarFunctor X).isCocontinuousLinear
  obtain ⟨r, hr⟩ := exists_monoidal_natIso_center (k := k) (scalarFunctor X).functor
    (point X.bop).central.left (scalarFunctor X).monoidal
    (point X.bop).central.leftBraided.toMonoidal
    hadd hlin hcol
    (point X.bop).central.left_additive (point X.bop).central.left_linear
    (point X.bop).central.left_preservesColimits (tensorRight_cocontinuous X)
  have h₄ := PrTensorLemmas.isMonoidal_sectLCompProdCompTensorIso (scalarFunctor X).functor
    (regularExtension (A := X) (productBop ρ)).functor rfl (fun _ _ => rfl)
  have h₃ := PrTensorLemmas.isMonoidal_sectLCompProdCompTensorIso (Center.ofBraided X.carrier)
    (@Center.ofBraided X.carrier _ _ (reverseBraiding X.carrier)) rfl (fun _ _ => rfl)
  have he := isMonoidal_coevaluationIso ρ
  let s := (Prod.sectL X.carrier (𝟙_ X.bop.carrier))
  let l₁ := Functor.associator s (productBop ρ).functor (coevaluation ρ).right
  let l₂ := Functor.isoWhiskerLeft s (coevaluationIso ρ)
  let l₃ := PrTensorLemmas.sectLCompProdCompTensorIso (Center.ofBraided X.carrier)
    (@Center.ofBraided X.carrier _ _ (reverseBraiding X.carrier))
  let r₁ := PrTensorLemmas.sectLCompProdCompTensorIso (scalarFunctor X).functor
    (regularExtension (A := X) (productBop ρ)).functor
  have h₁ : NatTrans.IsMonoidal l₁.hom := inferInstance
  have h₂ : NatTrans.IsMonoidal l₂.hom := inferInstanceAs
    (NatTrans.IsMonoidal (Functor.whiskerLeft s (coevaluationIso ρ).hom))
  exact ⟨{
    leftIso := r₁ ≪≫ r
    leftIso_isMonoidal := isMonoidal_trans r₁ r h₄ hr
    rightIso := l₁ ≪≫ l₂ ≪≫ l₃
    rightIso_isMonoidal := isMonoidal_trans l₁ (l₂ ≪≫ l₃) h₁ (isMonoidal_trans l₂ l₃ h₂ h₃) }⟩

/-- The coevaluation restricted to the second factor is the point. -/
theorem coevaluation_inSnd (ρ : PrTensor.BrTensCat.Product X.bop X P) :
    Nonempty (CentralStructureIso
      (restrictTarget (alg (coevaluation ρ)) (inSnd ρ) (isCocontinuousLinear_inSnd ρ)).central
      (point X).central) := by
  obtain ⟨hadd, hlin, hcol⟩ := (scalarFunctor X).isCocontinuousLinear
  obtain ⟨r, hr⟩ := exists_monoidal_natIso_center (k := k) (scalarFunctor X).functor
    (point X).central.left (scalarFunctor X).monoidal (point X).central.leftBraided.toMonoidal
    hadd hlin hcol
    (point X).central.left_additive (point X).central.left_linear
    (point X).central.left_preservesColimits (tensorRight_cocontinuous X)
  have h₄ := PrTensorLemmas.isMonoidal_sectLCompProdCompTensorIso (scalarFunctor X).functor
    (regularExtension (A := X) (productBop ρ)).functor rfl (fun _ _ => rfl)
  have h₃ := PrTensorLemmas.isMonoidal_sectRCompProdCompTensorIso (Center.ofBraided X.carrier)
    (@Center.ofBraided X.carrier _ _ (reverseBraiding X.carrier)) rfl (fun _ _ => rfl)
  have he := isMonoidal_coevaluationIso ρ
  let s := (Prod.sectR (𝟙_ X.carrier) X.bop.carrier)
  let l₁ := Functor.associator s (productBop ρ).functor (coevaluation ρ).right
  let l₂ := Functor.isoWhiskerLeft s (coevaluationIso ρ)
  let l₃ := PrTensorLemmas.sectRCompProdCompTensorIso (Center.ofBraided X.carrier)
    (@Center.ofBraided X.carrier _ _ (reverseBraiding X.carrier))
  let r₁ := PrTensorLemmas.sectLCompProdCompTensorIso (scalarFunctor X).functor
    (regularExtension (A := X) (productBop ρ)).functor
  have h₁ : NatTrans.IsMonoidal l₁.hom := inferInstance
  have h₂ : NatTrans.IsMonoidal l₂.hom := inferInstanceAs
    (NatTrans.IsMonoidal (Functor.whiskerLeft s (coevaluationIso ρ).hom))
  exact ⟨{
    leftIso := r₁ ≪≫ r
    leftIso_isMonoidal := isMonoidal_trans r₁ r h₄ hr
    rightIso := l₁ ≪≫ l₂ ≪≫ l₃
    rightIso_isMonoidal := isMonoidal_trans l₁ (l₂ ≪≫ l₃) h₁ (isMonoidal_trans l₂ l₃ h₂ h₃) }⟩

end BraidedDualizability.Objects

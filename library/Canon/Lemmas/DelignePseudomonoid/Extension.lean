/-
Extension of functors and natural isomorphisms from pure tensors of a Deligne product.
-/
import Canon.CategoryTheory.Bicategory.Linear.DeligneMonoidal
import Canon.Lemmas.LinearGenerators.Basic
import Canon.Lemmas.DeligneProduct.LinearLift

/-!
# Extension from pure tensors

For a Deligne product `B : DeligneBox S` on finite semisimple `k`-linear categories and a
Deligne symmetric monoidal structure `V`:

* the pure tensors `x ⊠ y` generate `C ⊗ D`, the pure tensors `(x ⊠ y) ⊠ z` generate
  `(C ⊗ D) ⊗ E`, and the generator `1` generates the unit category;
* a bilinear functor on `C × D` extends to a 1-cell out of `C ⊗ D`
  (`DeligneBox.exists_hom_of_bilinear`), and an object of `A` to a 1-cell out of the unit
  category (`DeligneSymMonBicat.exists_hom_of_obj`);
* natural families of isomorphisms on pure tensors extend to invertible 2-cells
  (`DeligneBox.exists_iso_of_pure`, `DeligneBox.exists_iso_of_pure₃`,
  `DeligneSymMonBicat.exists_iso_of_unit_pure`, `DeligneSymMonBicat.exists_iso_of_pure_unit`).
-/

universe w v u

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod

namespace CategoryTheory.FinSemisimpleLinCat

variable {k : Type w} [Field k] {S : TensorAssociator (FinSemisimpleLinCat.{w, v, u} k)}
  (B : DeligneBox S) {C D E A : FinSemisimpleLinCat.{w, v, u} k}

/-- The pure tensors generate the Deligne product. -/
theorem DeligneBox.generates_pure :
    GeneratesSummands fun p : C × D => B.pure p.1 p.2 := fun Z => by
  obtain ⟨n, X, Y, p, s, h⟩ := (B.isDeligneProduct C D).exists_retract Z
  exact ⟨n, fun i => (X i, Y i), p, s, h⟩

/-- A property of the morphisms between two pure tensors which holds for the pure tensors of
morphisms and is stable under sums holds for all of them. -/
theorem DeligneBox.pure_induction {x x' : C} {y y' : D}
    {motive : (B.pure x y ⟶ B.pure x' y') → Prop} (zero : motive 0)
    (pure : ∀ (f : x ⟶ x') (g : y ⟶ y'), motive (B.pureHom f g))
    (add : ∀ φ ψ, motive φ → motive ψ → motive (φ + ψ)) (φ : B.pure x y ⟶ B.pure x' y') :
    motive φ := by
  obtain ⟨e, he⟩ := (B.isDeligneProduct C D).exists_homEquiv x x' y y'
  obtain ⟨t, rfl⟩ := e.surjective φ
  induction t using TensorProduct.induction_on with
  | zero => simpa only [map_zero] using zero
  | tmul f g => simpa only [he] using pure f g
  | add s t hs ht => simpa only [map_add] using add _ _ hs ht

/-- The pure tensor of morphisms with a zero morphism in the first variable is zero. -/
theorem DeligneBox.pureHom_zero_left {x x' : C} {y y' : D} (g : y ⟶ y') :
    B.pureHom (0 : x ⟶ x') g = 0 := by
  obtain ⟨e, he⟩ := (B.isDeligneProduct C D).exists_homEquiv x x' y y'
  exact (he 0 g).symm.trans (by rw [TensorProduct.zero_tmul, map_zero])

/-- The pure tensor of morphisms is additive in the first variable. -/
theorem DeligneBox.pureHom_add_left {x x' : C} {y y' : D} (f f' : x ⟶ x') (g : y ⟶ y') :
    B.pureHom (f + f') g = B.pureHom f g + B.pureHom f' g := by
  obtain ⟨e, he⟩ := (B.isDeligneProduct C D).exists_homEquiv x x' y y'
  exact ((he (f + f') g).symm.trans (by rw [TensorProduct.add_tmul, map_add])).trans
    (congrArg₂ (· + ·) (he f g) (he f' g))

/-- Composition of pure tensors of morphisms is factorwise. -/
theorem DeligneBox.pureHom_comp {x x' x'' : C} {y y' y'' : D} (f : x ⟶ x') (f' : x' ⟶ x'')
    (g : y ⟶ y') (g' : y' ⟶ y'') :
    B.pureHom (f ≫ f') (g ≫ g') = B.pureHom f g ≫ B.pureHom f' g' :=
  (B.box C D).map_comp (f ×ₘ g) (f' ×ₘ g')

/-- The pure tensor of identities is the identity. -/
theorem DeligneBox.pureHom_id (x : C) (y : D) : B.pureHom (𝟙 x) (𝟙 y) = 𝟙 (B.pure x y) :=
  (B.box C D).map_id (x, y)

/-- The pure tensor of a sum of morphisms in the first variable. -/
theorem DeligneBox.pureHom_sum_left {ι : Type*} (s : Finset ι) {x x' : C} {y y' : D}
    (f : ι → (x ⟶ x')) (g : y ⟶ y') :
    B.pureHom (∑ i ∈ s, f i) g = ∑ i ∈ s, B.pureHom (f i) g :=
  map_sum (AddMonoidHom.mk' (fun f : x ⟶ x' => B.pureHom f g)
    fun f f' => B.pureHom_add_left f f' g) f s

/-- The pure tensor of morphisms is additive in the second variable. -/
theorem DeligneBox.pureHom_add_right {x x' : C} {y y' : D} (f : x ⟶ x') (g g' : y ⟶ y') :
    B.pureHom f (g + g') = B.pureHom f g + B.pureHom f g' := by
  obtain ⟨e, he⟩ := (B.isDeligneProduct C D).exists_homEquiv x x' y y'
  exact ((he f (g + g')).symm.trans (by rw [TensorProduct.tmul_add, map_add])).trans
    (congrArg₂ (· + ·) (he f g) (he f g'))

/-- The pure tensor of a sum of morphisms in the second variable. -/
theorem DeligneBox.pureHom_sum_right {ι : Type*} (s : Finset ι) {x x' : C} {y y' : D}
    (f : x ⟶ x') (g : ι → (y ⟶ y')) :
    B.pureHom f (∑ i ∈ s, g i) = ∑ i ∈ s, B.pureHom f (g i) :=
  map_sum (AddMonoidHom.mk' (fun g : y ⟶ y' => B.pureHom f g)
    fun g g' => B.pureHom_add_right f g g') g s

/-- The pure tensors of the members of two generating families generate the Deligne product. -/
theorem DeligneBox.generates_pure_of {I J : Type*} {G : I → C} {H : J → D}
    (hG : GeneratesSummands G) (hH : GeneratesSummands H) :
    GeneratesSummands fun p : I × J => B.pure (G p.1) (H p.2) := by
  intro Z
  obtain ⟨n, j, p, s, hps⟩ := B.generates_pure (C := C) (D := D) Z
  choose m₁ q₁ a₁ b₁ hab₁ using fun i => hG (j i).1
  choose m₂ q₂ a₂ b₂ hab₂ using fun i => hH (j i).2
  let eqv := Fintype.equivFin (Σ i, Fin (m₁ i) × Fin (m₂ i))
  refine ⟨_, fun l => (q₁ _ (eqv.symm l).2.1, q₂ _ (eqv.symm l).2.2),
    fun l => p (eqv.symm l).1 ≫ B.pureHom (a₁ _ (eqv.symm l).2.1) (a₂ _ (eqv.symm l).2.2),
    fun l => B.pureHom (b₁ _ (eqv.symm l).2.1) (b₂ _ (eqv.symm l).2.2) ≫ s (eqv.symm l).1, ?_⟩
  refine (eqv.symm.sum_comp fun l => (p l.1 ≫ B.pureHom (a₁ _ l.2.1) (a₂ _ l.2.2)) ≫
    B.pureHom (b₁ _ l.2.1) (b₂ _ l.2.2) ≫ s l.1).trans ?_
  rw [Fintype.sum_sigma, ← hps]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc ∑ l : Fin (m₁ i) × Fin (m₂ i), (p i ≫ B.pureHom (a₁ i l.1) (a₂ i l.2)) ≫
        B.pureHom (b₁ i l.1) (b₂ i l.2) ≫ s i
      = p i ≫ B.pureHom (∑ l, a₁ i l ≫ b₁ i l) (∑ l, a₂ i l ≫ b₂ i l) ≫ s i := by
        rw [B.pureHom_sum_left, Preadditive.sum_comp, Preadditive.comp_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [B.pureHom_sum_right, Preadditive.sum_comp, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun l' _ => ?_
        rw [B.pureHom_comp]
        simp only [Category.assoc]
    _ = p i ≫ s i := by rw [hab₁, hab₂, B.pureHom_id]; exact congrArg _ (Category.id_comp _)

/-- Every family of all objects generates. -/
theorem generatesSummands_id : GeneratesSummands fun x : C => x :=
  fun Z => ⟨1, fun _ => Z, fun _ => 𝟙 Z, fun _ => 𝟙 Z, by simp⟩

/-- The pure tensors `(x ⊠ y) ⊠ z` generate a threefold product. -/
theorem DeligneBox.generates_pure₃ :
    GeneratesSummands fun p : (C × D) × E => B.pure (B.pure p.1.1 p.1.2) p.2 :=
  B.generates_pure_of B.generates_pure generatesSummands_id

/-- A bilinear functor on `C × D` extends to a 1-cell out of `C ⊗ D`. -/
theorem DeligneBox.exists_hom_of_bilinear (T : C × D ⥤ A)
    (hT : ∀ (X X' : C) (Y Y' : D),
      ∃ b : TensorProduct k (X ⟶ X') (Y ⟶ Y') →ₗ[k] (T.obj (X, Y) ⟶ T.obj (X', Y')),
        ∀ (f : X ⟶ X') (g : Y ⟶ Y'), b (f ⊗ₜ[k] g) = T.map (f ×ₘ g)) :
    ∃ F : S.tensorObj C D ⟶ A, Nonempty (B.box C D ⋙ F.functor ≅ T) := by
  choose b hb using hT
  choose e he using (B.isDeligneProduct C D).exists_homEquiv
  let L : TensorCat.LinearProduct k C.carrier D.carrier ⥤ S.tensorObj C D :=
    { obj := fun p => B.pure p.1 p.2
      map := fun {p q} t => e p.1 q.1 p.2 q.2 t
      map_id := fun p => (he _ _ _ _ (𝟙 p.1) (𝟙 p.2)).trans ((B.box C D).map_id _)
      map_comp := fun {p q r} s t =>
        TensorCat.map_map₂_comp_of_tmul (e _ _ _ _).toLinearMap (he _ _ _ _)
          (e _ _ _ _).toLinearMap (he _ _ _ _) (e _ _ _ _).toLinearMap (he _ _ _ _) s t }
  have : L.Additive := ⟨fun {p q s t} => (e p.1 q.1 p.2 q.2).map_add s t⟩
  have : L.Linear k := ⟨fun {p q} s a => (e p.1 q.1 p.2 q.2).map_smul a s⟩
  have : L.Full := ⟨fun {p q} φ => ⟨(e p.1 q.1 p.2 q.2).symm φ,
    (e _ _ _ _).apply_symm_apply φ⟩⟩
  have : L.Faithful := ⟨fun {p q} _ _ h => (e p.1 q.1 p.2 q.2).injective h⟩
  let T' : TensorCat.LinearProduct k C.carrier D.carrier ⥤ A :=
    { obj := fun p => T.obj (p.1, p.2)
      map := fun {p q} t => b p.1 q.1 p.2 q.2 t
      map_id := fun p => (hb _ _ _ _ (𝟙 p.1) (𝟙 p.2)).trans (T.map_id _)
      map_comp := fun {p q r} s t =>
        TensorCat.map_map₂_comp_of_tmul (b _ _ _ _) (hb _ _ _ _) (b _ _ _ _) (hb _ _ _ _)
          (b _ _ _ _) (hb _ _ _ _) s t }
  have : T'.Additive := ⟨fun {p q s t} => (b p.1 q.1 p.2 q.2).map_add s t⟩
  have : T'.Linear k := ⟨fun {p q} s a => (b p.1 q.1 p.2 q.2).map_smul a s⟩
  obtain ⟨F, _, _, ⟨i⟩⟩ := exists_functor_extension (k := k) L (fun Z => by
    obtain ⟨n, X, Y, p, s, h⟩ := (B.isDeligneProduct C D).exists_retract Z
    exact ⟨n, fun j => (X j, Y j), p, s, h⟩) T'
  refine ⟨⟨F⟩, ⟨NatIso.ofComponents (fun p => i.app p) fun {p q} f => ?_⟩⟩
  have h1 := i.hom.naturality (X := p) (Y := q) (TensorCat.LinearProduct.homMk f.1 f.2)
  have h2 : L.map (TensorCat.LinearProduct.homMk (p := p) (q := q) f.1 f.2) =
      (B.box C D).map f := he p.1 q.1 p.2 q.2 f.1 f.2
  exact ((congrArg (fun t => F.map t ≫ i.hom.app q) h2).symm.trans h1).trans
    (congrArg (i.hom.app p ≫ ·) (hb _ _ _ _ f.1 f.2))

/-- A natural family of isomorphisms at the pure tensors extends to an invertible 2-cell. -/
theorem DeligneBox.exists_iso_of_pure {F F' : S.tensorObj C D ⟶ A}
    (τ : ∀ x y, F.functor.obj (B.pure x y) ≅ F'.functor.obj (B.pure x y))
    (nat : ∀ {x x' : C} {y y' : D} (f : x ⟶ x') (g : y ⟶ y'),
      F.functor.map (B.pureHom f g) ≫ (τ x' y').hom =
        (τ x y).hom ≫ F'.functor.map (B.pureHom f g)) :
    ∃ η : F ≅ F', ∀ x y, appIso η (B.pure x y) = τ x y := by
  obtain ⟨η, hη⟩ := B.generates_pure.exists_iso (F := F.functor) (F' := F'.functor)
    (fun p => τ p.1 p.2) fun p q φ => by
      induction φ using B.pure_induction with
      | zero => simp
      | pure f g => exact nat f g
      | add φ ψ hφ hψ => simp [Functor.map_add, hφ, hψ]
  exact ⟨Hom.isoMk η, fun x y => Iso.ext (hη (x, y))⟩

/-- A natural family of isomorphisms at the pure tensors `(x ⊠ y) ⊠ z` extends to an invertible
2-cell. -/
theorem DeligneBox.exists_iso_of_pure₃ {F F' : S.tensorObj (S.tensorObj C D) E ⟶ A}
    (τ : ∀ x y z, F.functor.obj (B.pure (B.pure x y) z) ≅ F'.functor.obj (B.pure (B.pure x y) z))
    (nat : ∀ {x x' : C} {y y' : D} {z z' : E} (f : x ⟶ x') (g : y ⟶ y') (h : z ⟶ z'),
      F.functor.map (B.pureHom (B.pureHom f g) h) ≫ (τ x' y' z').hom =
        (τ x y z).hom ≫ F'.functor.map (B.pureHom (B.pureHom f g) h)) :
    ∃ η : F ≅ F', ∀ x y z, appIso η (B.pure (B.pure x y) z) = τ x y z := by
  obtain ⟨η, hη⟩ := B.generates_pure₃.exists_iso (F := F.functor) (F' := F'.functor)
    (fun p => τ p.1.1 p.1.2 p.2) fun p q φ => by
      induction φ using B.pure_induction with
      | zero => simp
      | pure f h =>
        induction f using B.pure_induction with
        | zero => simp [B.pureHom_zero_left]
        | pure f g => exact nat f g h
        | add φ ψ hφ hψ => simp [B.pureHom_add_left, Functor.map_add, hφ, hψ]
      | add φ ψ hφ hψ => simp [Functor.map_add, hφ, hψ]
  exact ⟨Hom.isoMk η, fun x y z => Iso.ext (hη ((x, y), z))⟩

namespace DeligneSymMonBicat

variable (V : DeligneSymMonBicat.{w, v, u} k)

/-- The generator generates the unit category. -/
theorem generates_unitObj : GeneratesSummands fun _ : PUnit.{1} => V.unitObj :=
  GeneratesSummands.of_bicone fun Z => by
    obtain ⟨n, b, hb, hZ⟩ := V.unitObj_generates Z
    exact ⟨n, fun _ => PUnit.unit, b, hb, hZ⟩

/-- An endomorphism of the generator is a scalar. -/
theorem exists_eq_smul (φ : V.unitObj ⟶ V.unitObj) : ∃ a : k, φ = a • 𝟙 V.unitObj :=
  (V.unitObj_scalar.surjective φ).imp fun _ h => h.symm

/-- An object of `A` is the value at the generator of a 1-cell out of the unit category. -/
theorem exists_hom_of_obj (X : A) :
    ∃ e : V.monoidal.tensorUnit.unit ⟶ A, Nonempty (e.functor.obj V.unitObj ≅ X) := by
  choose a ha using V.exists_eq_smul
  have hu : ∀ {r r' : k}, r • 𝟙 V.unitObj = r' • 𝟙 V.unitObj → r = r' := fun h =>
    V.unitObj_scalar.injective h
  let L := inducedFunctor fun _ : PUnit.{u + 1} => V.unitObj
  have : L.Linear k := { map_smul := fun _ _ => rfl }
  let T : InducedCategory V.monoidal.tensorUnit.unit.carrier
      (fun _ : PUnit.{u + 1} => V.unitObj) ⥤ A :=
    { obj := fun _ => X
      map := fun f => a f.hom • 𝟙 X
      map_id := fun _ => by
        rw [InducedCategory.id_hom, show a (𝟙 V.unitObj) = 1 from hu (by rw [← ha, one_smul]), one_smul]
      map_comp := fun f g => by
        have h : a (f ≫ g).hom = a g.hom * a f.hom := hu (by
          rw [← ha, InducedCategory.comp_hom]
          conv_lhs => rw [ha f.hom, ha g.hom]
          rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, mul_comm])
        rw [h, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, mul_comm] }
  have : T.Additive := ⟨fun {p q f g} => by
    change a (f.hom + g.hom) • 𝟙 X = a f.hom • 𝟙 X + a g.hom • 𝟙 X
    rw [show a (f.hom + g.hom) = a f.hom + a g.hom from
      hu (by rw [← ha, add_smul, ← ha, ← ha]), add_smul]⟩
  have : T.Linear k := ⟨fun {p q} f r => by
    change a (r • f.hom) • 𝟙 X = r • a f.hom • 𝟙 X
    rw [show a (r • f.hom) = r * a f.hom from
      hu (by rw [← ha, mul_smul, ← ha]), mul_smul]⟩
  obtain ⟨F, _, _, ⟨i⟩⟩ := exists_functor_extension (k := k) L
    (GeneratesSummands.of_bicone fun Z => by
      obtain ⟨n, b, hb, hZ⟩ := V.unitObj_generates Z
      exact ⟨n, fun _ => PUnit.unit, b, hb, hZ⟩) T
  exact ⟨⟨F⟩, ⟨i.app PUnit.unit⟩⟩

/-- A scalar moves from one variable of a pure tensor of morphisms to the other. -/
theorem pureHom_smul_swap {x x' : C} {y y' : D} (r : k) (f : x ⟶ x') (g : y ⟶ y') :
    V.box.pureHom (r • f) g = V.box.pureHom f (r • g) := by
  obtain ⟨e, he⟩ := (V.box.isDeligneProduct C D).exists_homEquiv x x' y y'
  exact ((he (r • f) g).symm.trans (by rw [TensorProduct.smul_tmul])).trans (he f (r • g))

/-- The pure tensors `1 ⊠ x` generate the product of the unit category with `C`. -/
theorem generates_unit_pure :
    GeneratesSummands fun p : PUnit.{1} × C => V.box.pure V.unitObj p.2 :=
  V.box.generates_pure_of V.generates_unitObj generatesSummands_id

/-- The pure tensors `x ⊠ 1` generate the product of `C` with the unit category. -/
theorem generates_pure_unit :
    GeneratesSummands fun p : C × PUnit.{1} => V.box.pure p.1 V.unitObj :=
  V.box.generates_pure_of generatesSummands_id V.generates_unitObj

/-- A family of isomorphisms at the pure tensors `1 ⊠ x`, natural in `x`, extends to an
invertible 2-cell. -/
theorem exists_iso_of_unit_pure {F F' : V.monoidal.tensorObj V.monoidal.tensorUnit.unit C ⟶ A}
    (τ : ∀ x, F.functor.obj (V.box.pure V.unitObj x) ≅ F'.functor.obj (V.box.pure V.unitObj x))
    (nat : ∀ {x x' : C} (g : x ⟶ x'),
      F.functor.map (V.box.pureHom (𝟙 V.unitObj) g) ≫ (τ x').hom =
        (τ x).hom ≫ F'.functor.map (V.box.pureHom (𝟙 V.unitObj) g)) :
    ∃ η : F ≅ F', ∀ x, appIso η (V.box.pure V.unitObj x) = τ x := by
  obtain ⟨η, hη⟩ := V.generates_unit_pure.exists_iso (F := F.functor) (F' := F'.functor)
    (fun p => τ p.2) fun p q φ => by
      induction φ using V.box.pure_induction with
      | zero => simp
      | pure f g =>
        obtain ⟨r, rfl⟩ := V.exists_eq_smul f
        rw [V.pureHom_smul_swap]
        exact nat (r • g)
      | add φ ψ hφ hψ => simp [Functor.map_add, hφ, hψ]
  exact ⟨Hom.isoMk η, fun x => Iso.ext (hη (PUnit.unit, x))⟩

/-- A family of isomorphisms at the pure tensors `x ⊠ 1`, natural in `x`, extends to an
invertible 2-cell. -/
theorem exists_iso_of_pure_unit {F F' : V.monoidal.tensorObj C V.monoidal.tensorUnit.unit ⟶ A}
    (τ : ∀ x, F.functor.obj (V.box.pure x V.unitObj) ≅ F'.functor.obj (V.box.pure x V.unitObj))
    (nat : ∀ {x x' : C} (g : x ⟶ x'),
      F.functor.map (V.box.pureHom g (𝟙 V.unitObj)) ≫ (τ x').hom =
        (τ x).hom ≫ F'.functor.map (V.box.pureHom g (𝟙 V.unitObj))) :
    ∃ η : F ≅ F', ∀ x, appIso η (V.box.pure x V.unitObj) = τ x := by
  obtain ⟨η, hη⟩ := V.generates_pure_unit.exists_iso (F := F.functor) (F' := F'.functor)
    (fun p => τ p.1) fun p q φ => by
      induction φ using V.box.pure_induction with
      | zero => simp
      | pure f g =>
        obtain ⟨r, rfl⟩ := V.exists_eq_smul g
        rw [← V.pureHom_smul_swap]
        exact nat (r • f)
      | add φ ψ hφ hψ => simp [Functor.map_add, hφ, hψ]
  exact ⟨Hom.isoMk η, fun x => Iso.ext (hη (x, PUnit.unit))⟩

end DeligneSymMonBicat

end CategoryTheory.FinSemisimpleLinCat

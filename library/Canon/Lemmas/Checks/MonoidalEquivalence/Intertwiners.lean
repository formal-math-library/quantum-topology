/-
The equivalence of intertwiner spaces of a unitary monoidal equivalence.
-/
import Canon.Lemmas.Checks.MonoidalEquivalence.Functor

/-!
# From categories to intertwiner spaces

A unitary monoidal equivalence of the categories of finite-dimensional unitary corepresentations
permutes the classes of irreducible corepresentations and gives linear isomorphisms of the
intertwiner spaces of words.  Hence the monoidal equivalence of categories is the monoidal
equivalence by intertwiner spaces.

## Main results

* `Checks.MonoidalEquivalence.exists_isRepresentatives`: there are representatives of the classes
  of irreducible corepresentations.
* `Checks.MonoidalEquivalence.isMonoidallyEquivalent_iff`: the two notions of monoidal equivalence
  agree, for all choices of representatives.
-/

open CategoryTheory MonoidalCategory UnitaryCorep TensorCat.DaggerCategory CompactMatrixQuantumGroup
  Functor.LaxMonoidal

noncomputable section

universe u v w

namespace Checks.MonoidalEquivalence

section Monoidal

variable {C : Type*} [Category* C] [MonoidalCategory C] {D : Type*} [Category* D]
  [MonoidalCategory D] (F : C ⥤ D) [F.LaxMonoidal] {P Q R S : C} {P' Q' R' S' : D}

/-- The structure maps of a monoidal functor respect the joining of words, one letter at a time. -/
theorem join_step (p : P' ⟶ F.obj P) (q : Q' ⟶ F.obj Q) (r : R' ⟶ F.obj R) (s : S' ⟶ F.obj S)
    (j : Q ⊗ R ⟶ S) (j' : Q' ⊗ R' ⟶ S') (h : j' ≫ s = (q ⊗ₘ r) ≫ μ F Q R ≫ F.map j) :
    ((α_ P' Q' R').hom ≫ P' ◁ j') ≫ (p ⊗ₘ s) ≫ μ F P S =
      (((p ⊗ₘ q) ≫ μ F P Q) ⊗ₘ r) ≫ μ F (P ⊗ Q) R ≫ F.map ((α_ P Q R).hom ≫ P ◁ j) := by
  rw [Category.assoc, whiskerLeft_comp_tensorHom_assoc, h, ← tensorHom_comp_whiskerLeft,
    Category.assoc, ← associator_naturality_assoc, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, μ_natural_right, ← associativity_assoc, ← F.map_comp,
    ← tensorHom_comp_whiskerRight, Category.assoc]

/-- The structure maps of a monoidal functor respect a trivial object behind another one. -/
theorem unit_step_right (p : P' ⟶ F.obj P) (q : Q' ⟶ F.obj Q) (c : 𝟙_ C ⟶ Q) (c' : 𝟙_ D ⟶ Q')
    (h : c' ≫ q = ε F ≫ F.map c) :
    ((ρ_ P').inv ≫ P' ◁ c') ≫ (p ⊗ₘ q) ≫ μ F P Q = p ≫ F.map ((ρ_ P).inv ≫ P ◁ c) := by
  rw [Category.assoc, whiskerLeft_comp_tensorHom_assoc, h, rightUnitor_inv_comp_tensorHom_assoc,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, μ_natural_right, right_unitality_inv_assoc,
    F.map_comp]

/-- The structure maps of a monoidal functor respect a trivial object in front of another one. -/
theorem unit_step_left (p : P' ⟶ F.obj P) (q : Q' ⟶ F.obj Q) (c : 𝟙_ C ⟶ Q) (c' : 𝟙_ D ⟶ Q')
    (h : c' ≫ q = ε F ≫ F.map c) :
    ((λ_ P').inv ≫ c' ▷ P') ≫ (q ⊗ₘ p) ≫ μ F Q P = p ≫ F.map ((λ_ P).inv ≫ c ▷ P) := by
  rw [Category.assoc, whiskerRight_comp_tensorHom_assoc, h, leftUnitor_inv_comp_tensorHom_assoc,
    comp_whiskerRight, Category.assoc, μ_natural_left, left_unitality_inv_assoc, F.map_comp]

end Monoidal

variable {n m : ℕ} {G : CompactMatrixQuantumGroup.{u} n} {H : CompactMatrixQuantumGroup.{u} m}
  {I : Type v} {J : Type w}

section Representatives

/-- The trivial corepresentation is irreducible. -/
theorem isIrreducible_unit : (𝟙_ (UnitaryCorep G)).IsIrreducible := by
  refine ⟨Nat.one_ne_zero, fun f => ?_⟩
  let T : Matrix (Fin 1) (Fin 1) ℂ := Hom.matrix f
  refine ⟨T 0 0, hom_ext (show T = T 0 0 • 1 from Matrix.ext fun i j => ?_)⟩
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one]

/-- There are representatives of the classes of irreducible corepresentations. -/
theorem exists_isRepresentatives (G : CompactMatrixQuantumGroup.{u} n) :
    ∃ (I : Type u) (X : I → UnitaryCorep G) (ε : I), IsRepresentatives X ε := by
  classical
  let s := isIsomorphicSetoid (UnitaryCorep G)
  let X : {c : Quotient s // c.out.IsIrreducible} → UnitaryCorep G := fun c =>
    if c.1 = ⟦𝟙_ (UnitaryCorep G)⟧ then 𝟙_ (UnitaryCorep G) else c.1.out
  have hX : ∀ c, Nonempty (X c ≅ c.1.out) := fun c => by
    by_cases h : c.1 = ⟦𝟙_ (UnitaryCorep G)⟧
    · simp only [X, if_pos h]
      exact Quotient.exact ((Quotient.out_eq c.1).trans h).symm
    · simp only [X, if_neg h]
      exact ⟨Iso.refl _⟩
  have hout : ∀ V : UnitaryCorep G, Nonempty ((⟦V⟧ : Quotient s).out ≅ V) := fun V =>
    Quotient.exact (s := s) (Quotient.out_eq _)
  have hε : (⟦𝟙_ (UnitaryCorep G)⟧ : Quotient s).out.IsIrreducible :=
    FreeOrth.isIrreducible_of_iso (hout _).some isIrreducible_unit
  refine ⟨_, X, ⟨_, hε⟩, fun c => FreeOrth.isIrreducible_of_iso (hX c).some c.2,
    fun {c d} ⟨e⟩ => Subtype.ext ?_, fun V hV => ?_, if_pos rfl⟩
  · rw [← Quotient.out_eq c.1, ← Quotient.out_eq d.1]
    exact Quotient.sound ⟨(hX c).some.symm ≪≫ e ≪≫ (hX d).some⟩
  · obtain ⟨e⟩ := hout V
    let c : {c : Quotient s // c.out.IsIrreducible} := ⟨⟦V⟧, FreeOrth.isIrreducible_of_iso e hV⟩
    exact ⟨c, ⟨e.symm ≪≫ (hX c).some.symm⟩⟩

/-- The adjoint of an equality is the equality backwards. -/
theorem dagger_eqToHom {V W : UnitaryCorep G} (h : V = W) :
    dagger (eqToHom h) = eqToHom h.symm := by
  subst h
  exact dagger_id V

/-- Isomorphic corepresentations are unitarily isomorphic. -/
theorem exists_unitary_iso {V W : UnitaryCorep G} (e : V ≅ W) :
    ∃ e' : V ≅ W, dagger e'.hom = e'.inv := by
  obtain ⟨U, hU, h₁, h₂⟩ := FreeOrth.exists_unitary_intertwiner V.mat_mem_unitary W.mat_mem_unitary
    (T := Hom.matrix e.hom) e.hom.2 (S := Hom.matrix e.inv)
    (congrArg Hom.matrix e.hom_inv_id) (congrArg Hom.matrix e.inv_hom_id)
  exact ⟨FreeOrth.isoOfUnitary U hU h₁ h₂, rfl⟩

/-- Only corepresentations of dimension zero have a vanishing identity. -/
theorem id_eq_zero_iff {V : UnitaryCorep G} : 𝟙 V = 0 ↔ V.dim = 0 := by
  refine ⟨fun h => ?_, fun h => hom_ext (Matrix.ext fun i => (Fin.cast h i).elim0)⟩
  by_contra h0
  let i : Fin V.dim := ⟨0, Nat.pos_of_ne_zero h0⟩
  have h1 : (1 : Matrix (Fin V.dim) (Fin V.dim) ℂ) i i = 0 :=
    congrFun (congrFun (congrArg Hom.matrix h) i) i
  exact one_ne_zero ((Matrix.one_apply_eq i).symm.trans h1)

variable (F : UnitaryCorep G ⥤ UnitaryCorep H) [F.Additive] [F.Linear ℂ] [F.IsEquivalence]

/-- A corepresentation is irreducible exactly when its image is. -/
theorem isIrreducible_obj_iff {V : UnitaryCorep G} : (F.obj V).IsIrreducible ↔ V.IsIrreducible := by
  have h0 : (F.obj V).dim = 0 ↔ V.dim = 0 := by
    rw [← id_eq_zero_iff, ← id_eq_zero_iff, ← F.map_id, ← F.map_zero V V, F.map_injective.eq_iff]
  refine and_congr (not_congr h0) ⟨fun h f => ?_, fun h f => ?_⟩
  · obtain ⟨a, ha⟩ := h (F.map f)
    exact ⟨a, F.map_injective (by rw [ha, F.map_smul, F.map_id])⟩
  · obtain ⟨f, rfl⟩ := F.map_surjective f
    obtain ⟨a, rfl⟩ := h f
    exact ⟨a, by rw [F.map_smul, F.map_id]⟩

end Representatives

section Words

variable {X : I → UnitaryCorep G} {Z : I → UnitaryCorep H} (F : UnitaryCorep G ⥤ UnitaryCorep H)
  [F.Monoidal] (e : ∀ x, Z x ≅ F.obj (X x))

/-- The isomorphism from a tensor product of images to the image of the tensor product. -/
def listIso : ∀ (x : I) (l : List I), listProd Z x l ≅ F.obj (listProd X x l)
  | x, [] => e x
  | x, y :: l => (e x ⊗ᵢ listIso y l) ≪≫ Functor.Monoidal.μIso F _ _

/-- The isomorphism from the word of the images to the image of the word. -/
def wordIso (w : FreeSemigroup I) : word Z w ≅ F.obj (word X w) :=
  listIso F e w.head w.tail

variable {F e}

/-- The isomorphisms of words are unitary. -/
theorem dagger_listIso (hF : TensorCat.IsUnitaryMonoidalFunctor F)
    (he : ∀ x, dagger (e x).hom = (e x).inv) :
    ∀ x l, dagger (listIso F e x l).hom = (listIso F e x l).inv
  | x, [] => he x
  | x, y :: l => by
    change dagger (((e x).hom ⊗ₘ (listIso F e y l).hom) ≫ μ F _ _) =
      Functor.OplaxMonoidal.δ F _ _ ≫ ((e x).inv ⊗ₘ (listIso F e y l).inv)
    rw [dagger_comp, hF.2.1, dagger_tensorHom, he, dagger_listIso hF he y l]

/-- The isomorphisms of lists respect joining. -/
theorem listJoin_comp_listIso : ∀ (x : I) (l : List I) (y : I) (l' : List I),
    (listJoin Z x l y l').hom ≫ (listIso F e x (l ++ y :: l')).hom =
      ((listIso F e x l).hom ⊗ₘ (listIso F e y l').hom) ≫ μ F _ _ ≫ F.map (listJoin X x l y l').hom
  | x, [], y, l' => by
    change 𝟙 _ ≫ ((e x).hom ⊗ₘ (listIso F e y l').hom) ≫ μ F _ _ =
      ((e x).hom ⊗ₘ (listIso F e y l').hom) ≫ μ F _ _ ≫ F.map (𝟙 _)
    rw [Category.id_comp, F.map_id, Category.comp_id]
  | x, z :: l, y, l' =>
    join_step F (e x).hom (listIso F e z l).hom (listIso F e y l').hom
      (listIso F e z (l ++ y :: l')).hom (listJoin X z l y l').hom (listJoin Z z l y l').hom
      (listJoin_comp_listIso z l y l')

/-- The isomorphisms of words respect joining. -/
theorem join_comp_wordIso (v w : FreeSemigroup I) :
    (join Z v w).hom ≫ (wordIso F e (v * w)).hom =
      ((wordIso F e v).hom ⊗ₘ (wordIso F e w).hom) ≫ μ F _ _ ≫ F.map (join X v w).hom :=
  listJoin_comp_listIso _ _ _ _

variable (F e) [F.Additive] [F.Linear ℂ] [F.IsEquivalence]

/-- The isomorphisms of the intertwiner spaces of words. -/
def homEquiv (v w : FreeSemigroup I) : (word X v ⟶ word X w) ≃ₗ[ℂ] (word Z v ⟶ word Z w) :=
  LinearEquiv.ofBijective (F.mapLinearMap ℂ) ⟨F.map_injective, F.map_surjective⟩ ≪≫ₗ
    Linear.homCongr ℂ (wordIso F e v).symm (wordIso F e w).symm

variable {F e}

/-- The isomorphisms of intertwiner spaces are conjugated images. -/
theorem homEquiv_apply {v w : FreeSemigroup I} (f : word X v ⟶ word X w) :
    homEquiv F e v w f = (wordIso F e v).hom ≫ F.map f ≫ (wordIso F e w).inv :=
  show ((wordIso F e v).hom ≫ F.map f) ≫ (wordIso F e w).inv = _ from Category.assoc _ _ _

/-- The image of an intertwiner is determined by a commuting square. -/
theorem homEquiv_eq {v w : FreeSemigroup I} {f : word X v ⟶ word X w} {g : word Z v ⟶ word Z w}
    (h : g ≫ (wordIso F e w).hom = (wordIso F e v).hom ≫ F.map f) : homEquiv F e v w f = g := by
  rw [homEquiv_apply, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Composites go to composites. -/
theorem homEquiv_comp {u v w : FreeSemigroup I} (S : word X u ⟶ word X v)
    (T : word X v ⟶ word X w) :
    homEquiv F e u w (S ≫ T) = homEquiv F e u v S ≫ homEquiv F e v w T := by
  simp [homEquiv_apply]

/-- Adjoints go to adjoints. -/
theorem homEquiv_dagger (hF : TensorCat.IsUnitaryMonoidalFunctor F)
    (he : ∀ x, dagger (e x).hom = (e x).inv) {v w : FreeSemigroup I} (S : word X v ⟶ word X w) :
    homEquiv F e w v (dagger S) = dagger (homEquiv F e v w S) := by
  have h : ∀ w, dagger (wordIso F e w).hom = (wordIso F e w).inv := fun w =>
    dagger_listIso hF he w.head w.tail
  have h' : ∀ w, dagger (wordIso F e w).inv = (wordIso F e w).hom := fun w => by
    rw [← h, dagger_dagger]
  rw [homEquiv_apply, homEquiv_apply, dagger_comp, dagger_comp, h, h', hF.1, Category.assoc]

/-- Tensor products go to tensor products. -/
theorem homEquiv_tensorWord {v w v' w' : FreeSemigroup I} (S : word X v ⟶ word X w)
    (T : word X v' ⟶ word X w') :
    homEquiv F e _ _ (tensorWord S T) = tensorWord (homEquiv F e _ _ S) (homEquiv F e _ _ T) := by
  have h := join_comp_wordIso (F := F) (e := e) w w'
  have h' := join_comp_wordIso (F := F) (e := e) v v'
  rw [homEquiv_apply, homEquiv_apply, homEquiv_apply, ← cancel_mono (wordIso F e (w * w')).hom,
    ← cancel_epi (join Z v v').hom]
  simp only [tensorWord, F.map_comp, Category.assoc, Iso.inv_hom_id, Iso.hom_inv_id_assoc,
    Category.comp_id, h, reassoc_of% h', Iso.map_hom_inv_id_assoc]
  rw [← μ_natural_assoc, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
    Category.assoc, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id,
    Category.comp_id, Category.comp_id]

/-- The identity, as an intertwiner from `x` to `x ⊗ ε`, goes to the identity. -/
theorem isCastHom_homEquiv_right {ε : I} (hX : X ε = 𝟙_ _) (hZ : Z ε = 𝟙_ _)
    (he : eqToHom hZ.symm ≫ (e ε).hom = Functor.LaxMonoidal.ε F ≫ F.map (eqToHom hX.symm)) {x : I}
    {f : word X (.of x) ⟶ word X (.of x * .of ε)} (hf : IsCastHom f) :
    IsCastHom (homEquiv F e _ _ f) := by
  have hf' : f = (ρ_ (X x)).inv ≫ X x ◁ eqToHom hX.symm :=
    hf.unique ((isCastHom_inv (isCastHom_rightUnitor _)).comp
      (isCastHom_whiskerLeft _ (isCastHom_eqToHom _)))
  have h : homEquiv F e _ _ f = (ρ_ (Z x)).inv ≫ Z x ◁ eqToHom hZ.symm :=
    homEquiv_eq (hf' ▸ unit_step_right F (e x).hom (e ε).hom _ _ he)
  exact h ▸ (isCastHom_inv (isCastHom_rightUnitor _)).comp
    (isCastHom_whiskerLeft _ (isCastHom_eqToHom _))

/-- The identity, as an intertwiner from `x` to `ε ⊗ x`, goes to the identity. -/
theorem isCastHom_homEquiv_left {ε : I} (hX : X ε = 𝟙_ _) (hZ : Z ε = 𝟙_ _)
    (he : eqToHom hZ.symm ≫ (e ε).hom = Functor.LaxMonoidal.ε F ≫ F.map (eqToHom hX.symm)) {x : I}
    {f : word X (.of x) ⟶ word X (.of ε * .of x)} (hf : IsCastHom f) :
    IsCastHom (homEquiv F e _ _ f) := by
  have hf' : f = (λ_ (X x)).inv ≫ eqToHom hX.symm ▷ X x :=
    hf.unique ((isCastHom_inv (isCastHom_leftUnitor _)).comp
      (isCastHom_whiskerRight _ (isCastHom_eqToHom _)))
  have h : homEquiv F e _ _ f = (λ_ (Z x)).inv ≫ eqToHom hZ.symm ▷ Z x :=
    homEquiv_eq (hf' ▸ unit_step_left F (e x).hom (e ε).hom _ _ he)
  exact h ▸ (isCastHom_inv (isCastHom_leftUnitor _)).comp
    (isCastHom_whiskerRight _ (isCastHom_eqToHom _))

end Words

section Main

variable {X : I → UnitaryCorep G} {Y : J → UnitaryCorep H} {ε : I} {ε' : J}

/-- An equivalence of categories matches the classes of irreducible corepresentations. -/
theorem exists_equiv (F : UnitaryCorep G ⥤ UnitaryCorep H) [F.Additive] [F.Linear ℂ]
    [F.IsEquivalence] (hX : IsRepresentatives X ε) (hY : IsRepresentatives Y ε') :
    ∃ σ : I ≃ J, ∀ x, Nonempty (Y (σ x) ≅ F.obj (X x)) := by
  choose σ hσ using fun x =>
    hY.exists_iso (F.obj (X x)) ((isIrreducible_obj_iff F).2 (hX.isIrreducible x))
  refine ⟨.ofBijective σ ⟨fun x y h => ?_, fun j => ?_⟩, fun x => ⟨(hσ x).some.symm⟩⟩
  · have e : F.obj (X y) ≅ Y (σ x) := h ▸ (hσ y).some
    exact hX.eq_of_iso ⟨F.preimageIso ((hσ x).some ≪≫ e.symm)⟩
  · have e := F.objObjPreimageIso (Y j)
    obtain ⟨x, ⟨e'⟩⟩ := hX.exists_iso (F.objPreimage (Y j))
      ((isIrreducible_obj_iff F).1 (FreeOrth.isIrreducible_of_iso e (hY.isIrreducible j)))
    exact ⟨x, hY.eq_of_iso ⟨(hσ x).some.symm ≪≫ F.mapIso e'.symm ≪≫ e⟩⟩

/-- **The two notions of monoidal equivalence agree**: the categories of finite-dimensional unitary
corepresentations are equivalent by a unitary monoidal functor exactly when there is a monoidal
equivalence by intertwiner spaces, for any representatives of the irreducible corepresentations. -/
theorem isMonoidallyEquivalent_iff (hX : IsRepresentatives X ε) (hY : IsRepresentatives Y ε') :
    IsMonoidallyEquivalent G H ↔ Nonempty (IntertwinerEquiv X Y ε ε') := by
  refine ⟨fun ⟨F, _, _, _, _, hF⟩ => ?_, fun ⟨φ⟩ => φ.isMonoidallyEquivalent hX hY⟩
  obtain ⟨σ, hσ⟩ := exists_equiv F hX hY
  have hε : σ ε = ε' := by
    refine hY.eq_of_iso ⟨(hσ ε).some ≪≫ F.mapIso (eqToIso hX.unit_eq) ≪≫
      (Functor.Monoidal.εIso F).symm ≪≫ eqToIso hY.unit_eq.symm⟩
  have hZ : Y (σ ε) = 𝟙_ (UnitaryCorep H) := hε ▸ hY.unit_eq
  choose e₀ he₀ using fun x => exists_unitary_iso (hσ x).some
  obtain ⟨e, he, he'⟩ : ∃ e : ∀ x, Y (σ x) ≅ F.obj (X x), (∀ x, dagger (e x).hom = (e x).inv) ∧
      e ε = eqToIso hZ ≪≫ Functor.Monoidal.εIso F ≪≫ F.mapIso (eqToIso hX.unit_eq.symm) := by
    classical
    refine ⟨Function.update e₀ ε _, fun x => ?_, Function.update_self _ _ _⟩
    obtain rfl | hx := eq_or_ne x ε
    · rw [Function.update_self]
      change dagger (eqToHom hZ ≫ Functor.LaxMonoidal.ε F ≫ F.map (eqToHom hX.unit_eq.symm)) =
        (F.map (eqToHom hX.unit_eq) ≫ Functor.OplaxMonoidal.η F) ≫ eqToHom hZ.symm
      rw [dagger_comp, dagger_comp, hF.2.2, ← hF.1, dagger_eqToHom, dagger_eqToHom]
    · rw [Function.update_of_ne hx, he₀]
  exact ⟨{
    toEquiv := σ
    map_unit := hε
    map := homEquiv F e
    map_one x := homEquiv_eq (by rw [F.map_id, Category.id_comp, Category.comp_id])
    map_one_right x f := isCastHom_homEquiv_right hX.unit_eq hZ (by simp [he'])
    map_one_left x f := isCastHom_homEquiv_left hX.unit_eq hZ (by simp [he'])
    map_tensor := homEquiv_tensorWord
    map_dagger := homEquiv_dagger hF he
    map_comp := homEquiv_comp }⟩

end Main

end Checks.MonoidalEquivalence

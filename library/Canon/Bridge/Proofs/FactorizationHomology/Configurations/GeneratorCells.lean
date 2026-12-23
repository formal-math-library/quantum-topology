/-
The generators of a braided category among families of categories, read in the variables.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.Forms
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.ReadingProjections

/-!
# The generators in the variables

Morphisms of families of categories with the edge and the triangles of the balanced braided
structure of a category are, in the variables of its copies, the tensor product, the unit and
their whiskerings, and their isomorphisms the associator, the unitors and the braiding. A
morphism to one copy that depends on one member is a functor of that variable.

## Main definitions

* `GeneratorCells`: the isomorphisms of the generators and their four equations.
* `singleCoords`, `pairCoords`, `tripleCoords`: the variables of one, two and three copies.

## Main results

* `exists_generatorCells`: the isomorphisms from the edge and the triangles, the one of the
  multiplication by equalities.
* `exists_pair_factor`, `exists_triple_factor`: morphisms that depend on one member.
-/

universe w uE vE

open CategoryTheory MonoidalCategory PrTensor PrTensor.PrOp.Fam

noncomputable section

namespace FactorizationHomology.Bridge

set_option linter.checkUnivs false in
/-- The generators are, in the variables, the tensor product, the unit and their whiskerings, and
the isomorphisms between their composites the associator, the unitors and the braiding. -/
structure GeneratorCells {T₀ T₁ T₂ T₃ : Type uE} [Category.{vE} T₀] [Category.{vE} T₁]
    [Category.{vE} T₂] [Category.{vE} T₃] {E : Type uE} [Category.{vE} E] [MonoidalCategory E]
    [BraidedCategory E] (u : T₁ ⥤ E) (w₂ : T₂ ⥤ (Fin 2 → E)) (w₃ : T₃ ⥤ (Fin 3 → E))
    (unit : T₀ ⥤ T₁) (mul : T₂ ⥤ T₁) (mulLeft mulRight : T₃ ⥤ T₂)
    (unitLeft unitRight : T₁ ⥤ T₂) (swap : T₂ ⥤ T₂)
    (cellAssoc : ∀ x, mul.obj (mulLeft.obj x) ⟶ mul.obj (mulRight.obj x))
    (cellLeft : ∀ x, mul.obj (unitLeft.obj x) ⟶ x)
    (cellRight : ∀ x, mul.obj (unitRight.obj x) ⟶ x)
    (cellBraid : ∀ x, mul.obj x ⟶ mul.obj (swap.obj x)) where
  /-- The multiplication. -/
  mulIso : mul ⋙ u ≅ w₂ ⋙ tensorPair E
  /-- The unit. -/
  unitIso : unit ⋙ u ≅ (Functor.const _).obj (𝟙_ E)
  /-- The product of the first two variables. -/
  left₀ : mulLeft ⋙ w₂ ⋙ Pi.eval _ 0 ≅ w₃ ⋙ evalTensor 3 0 1
  /-- The third variable after the first product. -/
  left₁ : mulLeft ⋙ w₂ ⋙ Pi.eval _ 1 ≅ w₃ ⋙ Pi.eval _ 2
  /-- The first variable before the second product. -/
  right₀ : mulRight ⋙ w₂ ⋙ Pi.eval _ 0 ≅ w₃ ⋙ Pi.eval _ 0
  /-- The product of the last two variables. -/
  right₁ : mulRight ⋙ w₂ ⋙ Pi.eval _ 1 ≅ w₃ ⋙ evalTensor 3 1 2
  /-- The unit before a variable. -/
  unitLeft₀ : unitLeft ⋙ w₂ ⋙ Pi.eval _ 0 ≅ (Functor.const _).obj (𝟙_ E)
  /-- A variable after the unit. -/
  unitLeft₁ : unitLeft ⋙ w₂ ⋙ Pi.eval _ 1 ≅ u
  /-- A variable before the unit. -/
  unitRight₀ : unitRight ⋙ w₂ ⋙ Pi.eval _ 0 ≅ u
  /-- The unit after a variable. -/
  unitRight₁ : unitRight ⋙ w₂ ⋙ Pi.eval _ 1 ≅ (Functor.const _).obj (𝟙_ E)
  /-- The second variable of the exchange. -/
  swap₀ : swap ⋙ w₂ ⋙ Pi.eval _ 0 ≅ w₂ ⋙ Pi.eval _ 1
  /-- The first variable of the exchange. -/
  swap₁ : swap ⋙ w₂ ⋙ Pi.eval _ 1 ≅ w₂ ⋙ Pi.eval _ 0
  assoc : ∀ x, mulIso.hom.app (mulLeft.obj x) ≫ (left₀.hom.app x ⊗ₘ left₁.hom.app x) ≫
      (α_ ((w₃.obj x) 0) ((w₃.obj x) 1) ((w₃.obj x) 2)).hom =
    u.map (cellAssoc x) ≫ mulIso.hom.app (mulRight.obj x) ≫
      (right₀.hom.app x ⊗ₘ right₁.hom.app x)
  unit_left : ∀ x, mulIso.hom.app (unitLeft.obj x) ≫
      (unitLeft₀.hom.app x ⊗ₘ unitLeft₁.hom.app x) ≫ (λ_ (u.obj x)).hom = u.map (cellLeft x)
  unit_right : ∀ x, mulIso.hom.app (unitRight.obj x) ≫
      (unitRight₀.hom.app x ⊗ₘ unitRight₁.hom.app x) ≫ (ρ_ (u.obj x)).hom = u.map (cellRight x)
  braid : ∀ x, mulIso.hom.app x ≫ (β_ ((w₂.obj x) 0) ((w₂.obj x) 1)).hom =
    u.map (cellBraid x) ≫ mulIso.hom.app (swap.obj x) ≫
      (swap₀.hom.app x ⊗ₘ swap₁.hom.app x)

variable {k : Type w} [CommRing k] {A : CategoryTheory.Pr.{w, w, w + 1} k}

/-- The functor between the products of equal families. -/
def eqTotal {X Y : PrOp.Fam.{w} k} (e : X = Y) : X.total ⥤ Y.total :=
  match e with
  | rfl => 𝟭 _

/-- The variable of a copy of a category. -/
def singleCoords {X : PrOp.Fam.{w} k} (e : X = single A) : X.total ⥤ A.carrier :=
  eqTotal e ⋙ singleVal A

/-- The variables of two copies of a category. -/
def pairCoords {X : PrOp.Fam.{w} k} (e : X = pair A A) : X.total ⥤ (Fin 2 → A.carrier) :=
  eqTotal e ⋙ Functor.pi' fun
    | 0 => pairFst A A
    | 1 => pairSnd A A

/-- The variables of three copies of a category. -/
def tripleCoords {X : PrOp.Fam.{w} k} (e : X = triple A A A) :
    X.total ⥤ (Fin 3 → A.carrier) :=
  eqTotal e ⋙ Functor.pi' fun
    | 0 => tripleFst A A A
    | 1 => tripleSnd A A A
    | 2 => tripleThd A A A

theorem isEquivalence_singleCoords {X : PrOp.Fam.{w} k} (e : X = single A) :
    (singleCoords e).IsEquivalence := by
  subst e
  exact (CategoryTheory.Equivalence.mk (singleCoords (A := A) rfl)
    (Functor.pi' fun _ => 𝟭 A.carrier)
    (eqToIso (Functor.pi_ext _ _ fun i => by
      obtain rfl : i = 0 := Subsingleton.elim i 0
      rfl))
    (eqToIso rfl)).isEquivalence_functor

theorem isEquivalence_pairCoords {X : PrOp.Fam.{w} k} (e : X = pair A A) :
    (pairCoords e).IsEquivalence := by
  subst e
  exact (CategoryTheory.Equivalence.mk (pairCoords (A := A) rfl)
    (Functor.pi' fun
      | 0 => Pi.eval (fun _ : Fin 2 => A.carrier) 0
      | 1 => Pi.eval (fun _ : Fin 2 => A.carrier) 1)
    (eqToIso (Functor.pi_ext _ _ fun i => by fin_cases i <;> rfl))
    (eqToIso (Functor.pi_ext _ _ fun i => by fin_cases i <;> rfl))).isEquivalence_functor

theorem isEquivalence_tripleCoords {X : PrOp.Fam.{w} k} (e : X = triple A A A) :
    (tripleCoords e).IsEquivalence := by
  subst e
  exact (CategoryTheory.Equivalence.mk (tripleCoords (A := A) rfl)
    (Functor.pi' fun
      | 0 => Pi.eval (fun _ : Fin 3 => A.carrier) 0
      | 1 => Pi.eval (fun _ : Fin 3 => A.carrier) 1
      | 2 => Pi.eval (fun _ : Fin 3 => A.carrier) 2)
    (eqToIso (Functor.pi_ext _ _ fun i => by fin_cases i <;> rfl))
    (eqToIso (Functor.pi_ext _ _ fun i => by fin_cases i <;> rfl))).isEquivalence_functor

/-- A morphism to one copy that depends on one member is a functor of that member. -/
theorem exists_eval_factor {X : PrOp.Fam.{w} k} {B : CategoryTheory.Pr.{w, w, w + 1} k}
    (f : X ⟶ single B) (i₀ : Fin X.1) (h : ∀ i, Hom.index f i = some 0 → i = i₀) :
    ∃ G : X.cat i₀ ⥤ B.carrier, Hom.multi f = Pi.eval (fun i => X.cat i) i₀ ⋙ G := by
  obtain ⟨G, -, hG⟩ := f.2.2 0
  let x : X.total := fun i => (nonempty_carrier (X.2 i)).some
  refine ⟨PrTensor.single x i₀ ⋙ Pi.comap (fun i => X.cat i) Subtype.val ⋙ G, hG.trans ?_⟩
  exact congrArg (· ⋙ G) (Functor.pi_ext
    (Pi.comap (fun i => X.cat i) (Subtype.val :
      {i : Fin X.1 // f.1.1 (some i) = some (0 : Fin 1)} → Fin X.1))
    (Pi.eval (fun i => X.cat i) i₀ ⋙ PrTensor.single x i₀ ⋙
      Pi.comap (fun i => X.cat i) Subtype.val) fun i => by
      obtain ⟨i, hi⟩ := i
      obtain rfl := h i hi
      exact ((congrArg (Pi.eval (fun i => X.cat i) i ⋙ ·)
        (single_comp_eval_self x i)).trans (Functor.comp_id _)).symm)

/-- A morphism from two copies to one that depends on one member, in the variables. -/
theorem exists_pair_factor {X Y : PrOp.Fam.{w} k} (eX : X = pair A A) (eY : Y = single A)
    (f : X ⟶ Y) (j : Fin 2) (h : ∀ i, Hom.index f i ≠ none → (i : ℕ) = j) :
    ∃ G : A.carrier ⥤ A.carrier,
      Nonempty (Hom.functor f ⋙ singleCoords eY ≅ (pairCoords eX ⋙ Pi.eval _ j) ⋙ G) := by
  subst eX eY
  obtain ⟨G, hG⟩ := exists_eval_factor f j fun i hi =>
    Fin.ext (h i fun hn => by simp [hi] at hn)
  fin_cases j <;> exact ⟨G, ⟨eqToIso hG⟩⟩

/-- A morphism from three copies to one that depends on the middle member, in the variables. -/
theorem exists_triple_factor {X Y : PrOp.Fam.{w} k} (eX : X = triple A A A) (eY : Y = single A)
    (f : X ⟶ Y) (h : ∀ i, Hom.index f i ≠ none → (i : ℕ) = 1) :
    ∃ G : A.carrier ⥤ A.carrier,
      Nonempty (Hom.functor f ⋙ singleCoords eY ≅ (tripleCoords eX ⋙ Pi.eval _ 1) ⋙ G) := by
  subst eX eY
  obtain ⟨G, hG⟩ := exists_eval_factor f (1 : Fin 3) fun i hi =>
    Fin.ext (h i fun hn => by simp [hi] at hn)
  exact ⟨G, ⟨eqToIso hG⟩⟩

theorem inv_comp_inv_of_comp {X Y : PrOp.Fam.{w} k} {e g g' : X ⟶ Y} {p : e ⟶ g} {a : g ⟶ g'}
    {c : g' ⟶ e} (h : p ≫ a = Groupoid.inv c) : Groupoid.inv a ≫ Groupoid.inv p = c := by
  have h₁ : (p ≫ a) ≫ c = 𝟙 e := by rw [h, Groupoid.inv_comp]
  rw [← Category.comp_id (Groupoid.inv a ≫ Groupoid.inv p), ← h₁]
  simp

section Cancel

variable {C : Type*} [Category C] [MonoidalCategory C] {P Q X Y : C}

theorem id_cell {a c : P ⊗ Q ⟶ X} (h : a = c) :
    𝟙 (P ⊗ Q) ≫ (𝟙 P ⊗ₘ 𝟙 Q) ≫ a = c := by
  simp [h]

theorem id_cells {a c : P ⊗ Q ⟶ X ⊗ Y} (h : a = c) :
    𝟙 (P ⊗ Q) ≫ (𝟙 P ⊗ₘ 𝟙 Q) ≫ a = c ≫ 𝟙 (X ⊗ Y) ≫ (𝟙 X ⊗ₘ 𝟙 Y) := by
  simp [h]

theorem id_braid {a c : P ⊗ Q ⟶ X ⊗ Y} (h : a = c) :
    𝟙 (P ⊗ Q) ≫ a = c ≫ 𝟙 (X ⊗ Y) ≫ (𝟙 X ⊗ₘ 𝟙 Y) := by
  simp [h]

end Cancel

variable [MonoidalCategory A.carrier] [BraidedCategory A.carrier]

/-- **The generators of a braided category in the variables.** -/
theorem exists_generatorCells
    (tensor : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)))
    {X₀ X₁ X₂ X₃ : PrOp.Fam.{w} k} (e₁ : X₁ = single A) (e₂ : X₂ = pair A A)
    (e₃ : X₃ = triple A A A) {η : X₀ ⟶ X₁} {m : X₂ ⟶ X₁} {l r : X₃ ⟶ X₂} {a b : X₁ ⟶ X₂}
    {s : X₂ ⟶ X₂} {hl hr : X₃ ⟶ X₁} {ha hb i : X₁ ⟶ X₁} {hs : X₂ ⟶ X₁} (hi : i = 𝟙 X₁)
    {cl : hl ⟶ l ≫ m} {cr : hr ⟶ r ≫ m} {ca : ha ⟶ a ≫ m} {cb : hb ⟶ b ≫ m}
    {cs : hs ⟶ s ≫ m} {pl : hl ⟶ hr} {pa : i ⟶ ha} {pb : i ⟶ hb} {ps : m ⟶ hs}
    {hl' hr' : triple A A A ⟶ single A} {ha' hb' : single A ⟶ single A}
    {hs' : pair A A ⟶ single A} {cl' : hl' ⟶ tensorLeftHom A tensor ≫ tensorHom A tensor}
    {cr' : hr' ⟶ tensorRightHom A tensor ≫ tensorHom A tensor}
    {ca' : ha' ⟶ unitLeftHom A ≫ tensorHom A tensor}
    {cb' : hb' ⟶ unitRightHom A ≫ tensorHom A tensor}
    {cs' : hs' ⟶ Hom.swap A A ≫ tensorHom A tensor} {pl' : hl' ⟶ hr'}
    {pa' : 𝟙 (single A) ⟶ ha'} {pb' : 𝟙 (single A) ⟶ hb'} {ps' : tensorHom A tensor ⟶ hs'}
    (Hη : (⟨X₀, X₁, η⟩ : Arr k) = ⟨PrOp.Fam.empty k, single A, unitHom A⟩)
    (Hl : (⟨X₃, X₂, X₁, l, m, hl, cl⟩ : Tri k) =
      ⟨triple A A A, pair A A, single A, tensorLeftHom A tensor, tensorHom A tensor, hl', cl'⟩)
    (Hr : (⟨X₃, X₂, X₁, r, m, hr, cr⟩ : Tri k) =
      ⟨triple A A A, pair A A, single A, tensorRightHom A tensor, tensorHom A tensor, hr', cr'⟩)
    (Ha : (⟨X₁, X₂, X₁, a, m, ha, ca⟩ : Tri k) =
      ⟨single A, pair A A, single A, unitLeftHom A, tensorHom A tensor, ha', ca'⟩)
    (Hb : (⟨X₁, X₂, X₁, b, m, hb, cb⟩ : Tri k) =
      ⟨single A, pair A A, single A, unitRightHom A, tensorHom A tensor, hb', cb'⟩)
    (Hs : (⟨X₂, X₂, X₁, s, m, hs, cs⟩ : Tri k) =
      ⟨pair A A, pair A A, single A, Hom.swap A A, tensorHom A tensor, hs', cs'⟩)
    (Pl : HEq pl pl') (Pa : HEq pa pa') (Pb : HEq pb pb') (Ps : HEq ps ps')
    (El : pl' ≫ cr' = cl' ≫ associatorCell A tensor)
    (Ea : pa' ≫ ca' = Groupoid.inv (leftUnitorCell A tensor))
    (Eb : pb' ≫ cb' = Groupoid.inv (rightUnitorCell A tensor))
    (Es : ps' ≫ cs' = braidingCell A tensor) :
    ∃ G : GeneratorCells (singleCoords e₁) (pairCoords e₂) (tripleCoords e₃)
      (Hom.functor η) (Hom.functor m) (Hom.functor l) (Hom.functor r) (Hom.functor a)
      (Hom.functor b) (Hom.functor s)
      (fun x => cellApp (Groupoid.inv cl ≫ pl ≫ cr) x)
      (fun x => cellApp (Groupoid.inv ca ≫ Groupoid.inv pa ≫ eqToHom hi) x)
      (fun x => cellApp (Groupoid.inv cb ≫ Groupoid.inv pb ≫ eqToHom hi) x)
      (fun x => cellApp (ps ≫ cs) x),
      ∀ x, ∃ h, G.mulIso.hom.app x = eqToHom h := by
  subst e₁ e₂ e₃ hi
  simp only [Arr.mk.injEq, Tri.mk.injEq, heq_eq_eq, true_and] at Hη Hl Hr Ha Hb Hs
  obtain ⟨rfl, Hη⟩ := Hη
  obtain rfl := eq_of_heq Hη
  obtain ⟨rfl, rfl, rfl, Hl⟩ := Hl
  obtain rfl := eq_of_heq Hl
  obtain ⟨rfl, -, rfl, Hr⟩ := Hr
  obtain rfl := eq_of_heq Hr
  obtain ⟨rfl, -, rfl, Ha⟩ := Ha
  obtain rfl := eq_of_heq Ha
  obtain ⟨rfl, -, rfl, Hb⟩ := Hb
  obtain rfl := eq_of_heq Hb
  obtain ⟨rfl, -, rfl, Hs⟩ := Hs
  obtain rfl := eq_of_heq Hs
  obtain rfl := eq_of_heq Pl
  obtain rfl := eq_of_heq Pa
  obtain rfl := eq_of_heq Pb
  obtain rfl := eq_of_heq Ps
  have El' : Groupoid.inv cl ≫ pl ≫ cr = associatorCell A tensor := by
    rw [El, ← Category.assoc, Groupoid.inv_comp, Category.id_comp]
  refine ⟨{
    mulIso := NatIso.ofComponents (fun x => Iso.refl _) fun f => ?_
    unitIso := NatIso.ofComponents (fun x => Iso.refl _) fun f => ?_
    left₀ := NatIso.ofComponents (fun x => Iso.refl _) fun f => ?_
    left₁ := NatIso.ofComponents (fun x => Iso.refl _) fun f => ?_
    right₀ := NatIso.ofComponents (fun x => Iso.refl _) fun f => ?_
    right₁ := NatIso.ofComponents (fun x => Iso.refl _) fun f => ?_
    unitLeft₀ := NatIso.ofComponents (fun x => Iso.refl _) fun f => ?_
    unitLeft₁ := NatIso.ofComponents (fun x => Iso.refl _) fun f => ?_
    unitRight₀ := NatIso.ofComponents (fun x => Iso.refl _) fun f => ?_
    unitRight₁ := NatIso.ofComponents (fun x => Iso.refl _) fun f => ?_
    swap₀ := NatIso.ofComponents (fun x => Iso.refl _) fun f => ?_
    swap₁ := NatIso.ofComponents (fun x => Iso.refl _) fun f => ?_
    assoc := fun x => ?_
    unit_left := fun x => ?_
    unit_right := fun x => ?_
    braid := fun x => ?_ }, fun x => ⟨rfl, rfl⟩⟩
  case' refine_1 | refine_3 | refine_6 =>
    exact (Category.comp_id _).trans
      ((tensorHom_def (C := A.carrier) _ _).symm.trans (Category.id_comp _).symm)
  case' refine_2 | refine_4 | refine_5 | refine_7 | refine_8
      | refine_9 | refine_10 | refine_11 | refine_12 =>
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [El']
    exact id_cells (C := A.carrier) (rfl :
      (α_ ((tripleFst A A A).obj x) ((tripleSnd A A A).obj x) ((tripleThd A A A).obj x)).hom = _)
  · rw [show Groupoid.inv ca ≫ Groupoid.inv pa ≫ eqToHom rfl = leftUnitorCell A tensor by
      rw [eqToHom_refl, Category.comp_id]; exact inv_comp_inv_of_comp Ea]
    exact id_cell (C := A.carrier) (rfl : (λ_ ((singleVal A).obj x)).hom = _)
  · rw [show Groupoid.inv cb ≫ Groupoid.inv pb ≫ eqToHom rfl = rightUnitorCell A tensor by
      rw [eqToHom_refl, Category.comp_id]; exact inv_comp_inv_of_comp Eb]
    exact id_cell (C := A.carrier) (rfl : (ρ_ ((singleVal A).obj x)).hom = _)
  · rw [Es]
    exact id_braid (C := A.carrier) (rfl :
      (β_ ((pairFst A A).obj x) ((pairSnd A A).obj x)).hom = _)

end FactorizationHomology.Bridge

end

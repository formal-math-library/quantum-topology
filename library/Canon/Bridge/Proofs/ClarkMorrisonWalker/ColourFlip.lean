/-
The flips of circles as cylinders with seams, between comparisons of two colours.
-/
import Canon.Bridge.Proofs.BarNatan.LabelledSurface
import Canon.Bridge.Proofs.BarNatan.Twist
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.ChangeRing
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.ColourInvariance
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.FlippedCircle
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.StateComparison

/-!
# The twist at a state between comparisons of two colours

The flip of a set of circles is, up to a unit, a surface without dots that is false below, true
above on that set and joins each circle to its copy.  So between comparisons coloured by two
colours the flip of the circles on which these differ is a unit times the identity.

## Main results

* `Canon.ClarkMorrisonWalker.DisorientedSurface.IsColouredBy.xor_label`;
* `Canon.ClarkMorrisonWalker.exists_flipSurface`, `exists_flipSurface_smoothing`;
* `Canon.ClarkMorrisonWalker.FormalComparison.exists_unit_entry_twistEntry`.
-/

noncomputable section

open scoped Classical
open CategoryTheory Sum

namespace Canon.ClarkMorrisonWalker

open _root_.Canon.BarNatan LinkHomology DisorientedSurface UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

/-- Labels added to the colours of a coloured surface colour it. -/
theorem DisorientedSurface.IsColouredBy.xor_label {S T : DisorientedSmoothing}
    {f : DisorientedSurface S T} {cS : S.Circle ⊕ S.Mark × Bool → Bool}
    {cT : T.Circle ⊕ T.Mark × Bool → Bool} (h : f.IsColouredBy cS cT)
    {a : S.Circle ⊕ S.Mark → Bool} {b : T.Circle ⊕ T.Mark → Bool} (hl : f.IsLabelledBy a b) :
    f.IsColouredBy (fun x => cS x ^^ a (x.map id Prod.fst))
      (fun x => cT x ^^ b (x.map id Prod.fst)) := by
  obtain ⟨c, hc, hS, hT⟩ := h
  obtain ⟨l, hl, hlS, hlT⟩ := hl
  have key : ∀ x, atomColour (fun x => cS x ^^ a (x.map id Prod.fst))
      (fun x => cT x ^^ b (x.map id Prod.fst)) (fun z => c z ^^ l z) x =
        (atomColour cS cT c x ^^ atomLabel a b l x) := by
    rintro (x | x | ⟨z, t⟩)
    · rfl
    · rfl
    · cases t <;> simp [atomColour, atomLabel]
  refine ⟨fun z => c z ^^ l z, fun R hR x hx y hy => ?_, fun m t => ?_, fun m t => ?_⟩
  · rw [key, key, hc R hR x hx y hy, hl R hR x hx y hy]
  · rw [key, hS m t]
    exact congrArg (cS _ ^^ ·) (hlS m)
  · rw [key, hT m t]
    exact congrArg (cT _ ^^ ·) (hlT m)

section flip

/-- Multiples of two morphisms compose to the product multiple of their composite. -/
theorem smul_comp_smul {R : Type*} [CommRing R] {C : Type*} [Category C] [Preadditive C]
    [Linear R C] {X Y Z : C} (a b : R) (f : X ⟶ Y) (g : Y ⟶ Z) :
    (a • f) ≫ (b • g) = (a * b) • (f ≫ g) := by
  rw [Linear.smul_comp, Linear.comp_smul, smul_smul]

/-- Multiples of three morphisms composing to a multiple of the identity compose to the product
multiple of the identity. -/
theorem comp_eq_smul_id {R : Type*} [CommRing R] {C : Type*} [Category C] [Preadditive C]
    [Linear R C] {X Y Z : C} {a b c v : R} {f f' : X ⟶ Y} {g g' : Y ⟶ Z} {h h' : Z ⟶ X}
    {m : Y ⟶ X} {k : X ⟶ X} (hf : f' = a • f) (hg : g' = b • g) (hh : h' = c • h)
    (hm : g ≫ h = m) (hk : f ≫ m = k) (hv : k = v • 𝟙 X) :
    f' ≫ g' ≫ h' = (a * (b * c) * v) • 𝟙 X := by
  rw [hf, hg, hh, smul_comp_smul, smul_comp_smul, hm, hk, hv, smul_smul]

variable {A : Type} [Fintype A] [DecidableEq A]

/-- The disc below and the punctured torus above on one circle, as a spanned surface with a
handle. -/
theorem otherCob_flipCut (z : A) :
    _root_.BarNatan.otherCob (_root_.BarNatan.Cobordism.flipCut
        (_root_.BarNatan.circleLoops (Smoothing.ofCircles A)) z) =
      ((Cobordism.spanned (S := Smoothing.ofCircles A) (T := Smoothing.ofCircles A)
        (fun x x' => x = x' ∧ x' ≠ z) fun _ => 0).addTube (inr (inl z)) (inr (inl z))) := by
  rw [Cobordism.spanned_addTube_self]
  refine Cobordism.ext (Eq.symm ?_)
  let L : A → A → Prop := fun x x' => x = x' ∧ x' ≠ z
  let G : Atom (Smoothing.ofCircles A) (Smoothing.ofCircles A) → A ⊕ Unit :=
    Sum.elim inl (Sum.elim (fun y => if y = z then inr () else inl y) Fin.elim0)
  have hlink : ∀ a b, Relation.EqvGen (Cobordism.LinkStep (S := Smoothing.ofCircles A)
      (T := Smoothing.ofCircles A) L) a b ↔ G a = G b := fun a b => by
    constructor
    · intro h
      induction h with
      | rel a b h =>
        obtain ⟨x, x', rfl, rfl, rfl, hne⟩ := h
        exact (if_neg hne).symm
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    · intro h
      rcases a with a | a | a <;> rcases b with b | b | b <;>
        first | exact a.elim0 | exact b.elim0 | skip
      all_goals simp only [G, elim_inl, elim_inr] at h
      · obtain rfl := Sum.inl_injective h; exact .refl _
      · by_cases hb : b = z
        · simp [hb] at h
        · obtain rfl := Sum.inl_injective (h.trans (if_neg hb))
          exact .rel _ _ ⟨a, a, rfl, rfl, rfl, hb⟩
      · by_cases ha : a = z
        · simp [ha] at h
        · obtain rfl := Sum.inl_injective ((if_neg ha).symm.trans h)
          exact .symm _ _ (.rel _ _ ⟨a, a, rfl, rfl, rfl, ha⟩)
      · by_cases ha : a = z <;> by_cases hb : b = z <;> simp [ha, hb] at h
        · subst ha hb; exact .refl _
        · subst h; exact .refl _
  have e := _root_.BarNatan.spanned_components_eq (S := Smoothing.ofCircles A)
    (S' := Smoothing.ofCircles A)
    (O := _root_.BarNatan.circleLoops (Smoothing.ofCircles A))
    (O' := _root_.BarNatan.circleLoops (Smoothing.ofCircles A))
    (ε := Equiv.refl A) (ε' := Equiv.refl A)
    (_root_.BarNatan.Cobordism.flipCut (_root_.BarNatan.circleLoops (Smoothing.ofCircles A)) z)
    (L := L) (handles := Function.update (fun _ => 0) (inr (inl z)) (0 + 1)) rfl
    (fun x y => ?_) (fun x => ?_)
  · refine e.trans ((Multiset.map_congr rfl fun p _ => ?_).trans (Multiset.map_id _))
    refine ComponentData.ext ?_ rfl rfl
    refine (Finset.image_congr fun a _ => ?_).trans Finset.image_id
    rcases a with a | a | a <;> rfl
  · rw [hlink]
    rcases x with i | x
    · exact i.elim0
    rcases y with i | y
    · exact i.elim0
    rcases x with x | x <;> rcases y with y | y <;> rfl
  · rcases x with i | x
    · exact i.elim0
    refine Eq.symm ((Finset.sum_eq_ite (inr (inl z))
      fun a _ ha => Function.update_of_ne ha _ _).trans ?_)
    · refine (if_congr ((Cobordism.mem_linkClass (S := Smoothing.ofCircles A)
        (T := Smoothing.ofCircles A) L).trans (hlink _ _)) rfl rfl).trans ?_
      rw [Function.update_self]
      rcases x with x | x
      · show (if (inl x : A ⊕ Unit) = (if z = z then inr () else inl z) then 0 + 1 else 0) = 0
        exact if_neg fun h => by simp at h
      · show (if (if x = z then inr () else inl x : A ⊕ Unit) = (if z = z then inr () else inl z)
          then 0 + 1 else 0) = (Sum.elim (fun _ => 0) fun _ => 1 : A ⊕ Unit → ℕ)
            (if x = z then inr () else inl x)
        by_cases hx : x = z
        · rw [if_pos hx, if_pos rfl, if_pos rfl]; rfl
        · rw [if_neg hx, if_pos rfl, if_neg Sum.inl_ne_inr]; rfl

/-- A vector of which one is a unit multiple is that multiple divided by the unit. -/
theorem eq_inv_smul_of_eq_smul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {y m : M}
    {v : Rˣ} (h : y = (v : R) • m) : m = ((v⁻¹ : Rˣ) : R) • y := by
  rw [h, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

omit [Fintype A] [DecidableEq A] in
/-- Labels of circles agree when they agree at each circle. -/
theorem label_eq_iff {a b : A ⊕ Empty → Bool} : (∀ x, b (inl x) = a (inl x)) ↔ a = b :=
  ⟨fun h => funext (Sum.rec (fun x => (h x).symm) isEmptyElim), fun h _ => h ▸ rfl⟩

/-- **The flip of a set of circles is a surface with seams**, up to a unit: false below, true above
on the set, joining each circle to its copy. -/
theorem exists_flipSurface (s : Finset A) :
    ∃ (Z : DisorientedSurface (DisorientedSmoothing.ofCircles A)
        (DisorientedSmoothing.ofCircles A)) (hZ : Z.IsUndotted) (u : GaussianIntˣ),
      Z.Spans ∧ Z.eulerChar = 0 ∧
      Z.IsColouredBy (fun _ => false) (Sum.elim (fun x => decide (x ∈ s)) fun m => m.1.elim) ∧
      (∀ a b, Z.IsLabelledBy a b ↔ ∀ x, b (inl x) = a (inl x)) ∧
      (plainFunctor GaussianInt gaussianUnitI).map
          ((UndottedCob.changeRing (Int.castRingHom GaussianInt) 0).map
            (_root_.BarNatan.flipCircles (Smoothing.ofCircles A) s)) =
        (u : GaussianInt) • UndottedDisorientedCob.ofSurface
          (X := (plainFunctor GaussianInt gaussianUnitI).obj ⟨Smoothing.ofCircles A⟩)
          (Y := (plainFunctor GaussianInt gaussianUnitI).obj ⟨Smoothing.ofCircles A⟩) Z hZ := by
  have hω : (gaussianUnitI : GaussianInt) ^ 2 = -1 := by decide
  have hid : Cobordism.spanned (S := Smoothing.ofCircles A) (T := Smoothing.ofCircles A)
      (fun x x' : A => x = x') (fun _ => 0) = Cobordism.id (Smoothing.ofCircles A) := by
    refine (Cobordism.spanned_eq_relabel (S := Smoothing.ofCircles A) (T := Smoothing.ofCircles A) _
      (Equiv.refl A) rfl ?_ _ fun _ => rfl).trans (Cobordism.relabel_refl _)
    exact fun x x' => Iff.rfl
  have hidχ : (Cobordism.id (Smoothing.ofCircles A)).degree = 0 := by
    simp [Cobordism.degree, Cobordism.id_components, Cobordism.idComponents, Cobordism.cylinder]
  have hone : UndottedDisorientedCob.ofSurface (ω := gaussianUnitI)
      (X := (plainFunctor GaussianInt gaussianUnitI).obj ⟨Smoothing.ofCircles A⟩)
      (Y := (plainFunctor GaussianInt gaussianUnitI).obj ⟨Smoothing.ofCircles A⟩)
      (plainSurface (S := DisorientedSmoothing.ofCircles A)
        (T := DisorientedSmoothing.ofCircles A) (Cobordism.id (Smoothing.ofCircles A)))
      (isUndotted_plainSurface (S := DisorientedSmoothing.ofCircles A)
        (T := DisorientedSmoothing.ofCircles A) (Cobordism.isUndotted_id _)) = 𝟙 _ :=
    ((plainFunctor GaussianInt gaussianUnitI).map_id ⟨Smoothing.ofCircles A⟩).symm ▸
      (plainFunctor_map_ofCobordism (X := ⟨Smoothing.ofCircles A⟩)
        (Y := ⟨Smoothing.ofCircles A⟩) (Cobordism.id _) (Cobordism.isUndotted_id _)).symm
  induction s using Finset.induction_on with
  | empty =>
    let c : A → Bool := fun _ => false
    let Z := colourCylinder (S := DisorientedSmoothing.ofCircles A) (Equiv.refl A) c
    have hc : Z.IsColouredBy (fun _ => false) fun _ => false := by
      have e : (Sum.elim c (fun x => isEmptyElim x) : A ⊕ Empty × Bool → Bool) = fun _ =>
          false := by
        funext x; rcases x with x | x <;> [rfl; exact x.1.elim]
      exact (congrArg (Z.IsColouredBy fun _ => false) e).mp
        (isColouredBy_colourCylinder (S := DisorientedSmoothing.ofCircles A) (Equiv.refl A) c)
    have hl : ∀ a b, Z.IsLabelledBy a b ↔ ∀ x, b (inl x) = a (inl x) := fun a b =>
      isLabelledBy_colourCylinder_iff (S := DisorientedSmoothing.ofCircles A) _ _
    obtain ⟨v, hv'⟩ := exists_unit_ofSurface_eq_id (S := DisorientedSmoothing.ofCircles A)
      (rels := dottedNeckRelations GaussianInt gaussianUnitI) (f := Z) hω subset_rfl
      (isUndotted_colourCylinder (S := DisorientedSmoothing.ofCircles A) _ _)
      (spans_colourCylinder (S := DisorientedSmoothing.ofCircles A) _ _) hc
      (fun a b => (hl a b).trans label_eq_iff)
      (eulerChar_colourCylinder (S := DisorientedSmoothing.ofCircles A) _ _)
    have hv : UndottedDisorientedCob.ofSurface (ω := gaussianUnitI)
        (X := (plainFunctor GaussianInt gaussianUnitI).obj ⟨Smoothing.ofCircles A⟩)
        (Y := (plainFunctor GaussianInt gaussianUnitI).obj ⟨Smoothing.ofCircles A⟩) Z
        (isUndotted_colourCylinder (S := DisorientedSmoothing.ofCircles A) _ _) =
        (v : GaussianInt) • 𝟙 _ := Subtype.ext hv' 
    refine ⟨Z, isUndotted_colourCylinder (S := DisorientedSmoothing.ofCircles A) _ _, v⁻¹,
      spans_colourCylinder (S := DisorientedSmoothing.ofCircles A) _ _,
      eulerChar_colourCylinder (S := DisorientedSmoothing.ofCircles A) _ _, ?_, hl, ?_⟩
    · convert hc using 1
      funext x; rcases x with x | x <;> [simp; exact x.1.elim]
    · rw [_root_.BarNatan.flipCircles_empty, CategoryTheory.Functor.map_id,
        CategoryTheory.Functor.map_id]
      exact eq_inv_smul_of_eq_smul hv
  | @insert z s hz ih =>
    obtain ⟨Z, hZ, u, hsp, hχ, hc, hl, he⟩ := ih
    let Y := colourCylinder (S := DisorientedSmoothing.ofCircles A) (Equiv.refl A) (flipColour z)
    have hY : Y.IsUndotted := isUndotted_colourCylinder (S := DisorientedSmoothing.ofCircles A) _ _
    have hlY : ∀ a b, Y.IsLabelledBy a b ↔ ∀ x, b (inl x) = a (inl x) := fun a b =>
      isLabelledBy_colourCylinder_iff (S := DisorientedSmoothing.ofCircles A) _ _
    have hcY : Y.IsColouredBy (fun _ => false) (Sum.elim (flipColour z) fun x => x.1.elim) := by
      have e : Sum.elim (flipColour z) (fun x => isEmptyElim x) =
          Sum.elim (flipColour z) fun x : Empty × Bool => x.1.elim := by
        funext x; rcases x with x | x <;> [rfl; exact x.1.elim]
      exact e ▸ isColouredBy_colourCylinder (S := DisorientedSmoothing.ofCircles A) _ _
    obtain ⟨v, hv⟩ := exists_unit_ofSurface_eq_flipped
      (rels := dottedNeckRelations GaussianInt gaussianUnitI) (L := fun x x' : A => x = x')
      (x₀ := z) z subset_rfl hω hY
      (spans_colourCylinder (S := DisorientedSmoothing.ofCircles A) _ _) hcY rfl
      (fun x (e : x = z) => by subst e; rfl)
      (fun a b => (hlY a b).trans ⟨fun h C C' (e : C = C') => e ▸ (h C).symm,
        fun h x => (h x x rfl).symm⟩)
      (by rw [eulerChar_colourCylinder (S := DisorientedSmoothing.ofCircles A), hid, hidχ])
    have hflip : (plainFunctor GaussianInt gaussianUnitI).map
        ((UndottedCob.changeRing (Int.castRingHom GaussianInt) 0).map
          (_root_.BarNatan.flipCircles (Smoothing.ofCircles A) {z})) =
        ((v⁻¹ : GaussianIntˣ) : GaussianInt) • UndottedDisorientedCob.ofSurface
          (X := (plainFunctor GaussianInt gaussianUnitI).obj ⟨Smoothing.ofCircles A⟩)
          (Y := (plainFunctor GaussianInt gaussianUnitI).obj ⟨Smoothing.ofCircles A⟩) Y hY := by
      rw [_root_.BarNatan.flipCircles_singleton, Functor.map_sub, Functor.map_sub,
        CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      let g := (Cobordism.spanned (S := Smoothing.ofCircles A) (T := Smoothing.ofCircles A)
        (fun x x' : A => x = x' ∧ x' ≠ z) fun _ => 0).addTube (inr (inl z)) (inr (inl z))
      have hg : g.IsUndotted :=
        (congrArg Cobordism.IsUndotted (otherCob_flipCut z)).mp
          (_root_.BarNatan.isUndotted_otherCob _)
      have hcut : (_root_.BarNatan.labelledSurface (S := Smoothing.ofCircles A)
          (T := Smoothing.ofCircles A)
          (_root_.BarNatan.Cobordism.flipLabel
            (_root_.BarNatan.circleLoops (Smoothing.ofCircles A)) z)
          (Sum.elim (fun _ => 0) fun _ => 1)) =
          UndottedCob.ofCobordism (X := ⟨Smoothing.ofCircles A⟩) (Y := ⟨Smoothing.ofCircles A⟩)
            g hg := by
        unfold _root_.BarNatan.labelledSurface
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        exact Subtype.ext ((_root_.BarNatan.toUndotted_map_homMk _).trans
          (congrArg (localClass _) (otherCob_flipCut z)))
      rw [hcut]
      have hsub := eq_inv_smul_of_eq_smul (Subtype.ext hv :
        UndottedDisorientedCob.ofSurface (ω := gaussianUnitI)
          (X := (plainFunctor GaussianInt gaussianUnitI).obj ⟨Smoothing.ofCircles A⟩)
          (Y := (plainFunctor GaussianInt gaussianUnitI).obj ⟨Smoothing.ofCircles A⟩) Y hY =
        (v : GaussianInt) •
          (UndottedDisorientedCob.ofSurface
              (X := (plainFunctor GaussianInt gaussianUnitI).obj ⟨Smoothing.ofCircles A⟩)
              (Y := (plainFunctor GaussianInt gaussianUnitI).obj ⟨Smoothing.ofCircles A⟩)
              (plainSurface (S := DisorientedSmoothing.ofCircles A)
                (T := DisorientedSmoothing.ofCircles A) (Cobordism.spanned
                  (S := Smoothing.ofCircles A) (T := Smoothing.ofCircles A)
                  (fun x x' : A => x = x') fun _ => 0))
              (isUndotted_plainSurface (S := DisorientedSmoothing.ofCircles A)
                (T := DisorientedSmoothing.ofCircles A) (Cobordism.isUndotted_spanned _ _)) -
            UndottedDisorientedCob.ofSurface
              (X := (plainFunctor GaussianInt gaussianUnitI).obj ⟨Smoothing.ofCircles A⟩)
              (Y := (plainFunctor GaussianInt gaussianUnitI).obj ⟨Smoothing.ofCircles A⟩)
              (plainSurface (S := DisorientedSmoothing.ofCircles A)
                (T := DisorientedSmoothing.ofCircles A) g)
              (isUndotted_plainSurface (S := DisorientedSmoothing.ofCircles A)
                (T := DisorientedSmoothing.ofCircles A) hg)))
      refine Eq.trans (congrArg₂ (· - ·) (hone.symm.trans ?_) ?_) hsub
      · congr 1
        rw [hid]
      · exact (congrArg (plainFunctor GaussianInt gaussianUnitI).map
          (UndottedCob.changeRing_map_ofCobordism (Int.castRingHom GaussianInt) g hg)).trans
            (plainFunctor_map_ofCobordism _ _)
    refine ⟨Y.stack Z, hY.stack hZ, v⁻¹ * u, ?_, ?_, ?_, ?_, ?_⟩
    · refine (spans_stack_iff (spans_colourCylinder (S := DisorientedSmoothing.ofCircles A) _ _)
          hsp).2 fun b hb _ => funext ?_
      rintro (x | x)
      exacts [(hlY _ b).1 hb x, x.elim]
    · rw [eulerChar_stack, hχ, eulerChar_colourCylinder, add_zero]
    · refine hcY.stack ?_
      have h := hc.xor_label ((hl (Sum.elim (flipColour z) fun x => x.elim)
        (Sum.elim (flipColour z) fun x => x.elim)).2 fun _ => rfl)
      convert h using 1
      · funext x; rcases x with x | x <;> [simp; exact x.1.elim]
      · funext x; rcases x with x | x
        · by_cases hx : x = z <;> simp [flipColour, Finset.mem_insert, hx, hz]
        · exact x.1.elim
    · intro a b
      rw [isLabelledBy_stack_iff]
      constructor
      · rintro ⟨m, hm, hb⟩ x
        exact ((hl m b).1 hb x).trans ((hlY a m).1 hm x)
      · intro h
        exact ⟨a, (hlY a a).2 fun _ => rfl, (hl a b).2 h⟩
    · have e : _root_.BarNatan.flipCircles (Smoothing.ofCircles A) (insert z s) =
          _root_.BarNatan.flipCircles (Smoothing.ofCircles A) {z} ≫
            _root_.BarNatan.flipCircles (Smoothing.ofCircles A) s := by
        rw [_root_.BarNatan.flipCircles_comp]
        congr 1
        ext x
        by_cases hx : x = z <;> simp [Finset.mem_symmDiff, hx, hz]
      rw [e, Functor.map_comp, Functor.map_comp, hflip, he, Units.val_mul]
      exact (smul_comp_smul _ _ _ _).trans
        (congrArg (_ • ·) (Subtype.ext (DisorientedLocalCob.ofSurface_comp Y Z)))

omit [Fintype A] [DecidableEq A] in
/-- The flip of circles of a smoothing without ends is a surface with seams, up to a unit. -/
theorem exists_flipSurface_smoothing (S : Smoothing 0) (s : Finset S.Circle) :
    ∃ (Z : DisorientedSurface (DisorientedSmoothing.ofCircles S.Circle)
        (DisorientedSmoothing.ofCircles S.Circle)) (hZ : Z.IsUndotted) (u : GaussianIntˣ),
      Z.Spans ∧ Z.eulerChar = 0 ∧
      Z.IsColouredBy (fun _ => false) (Sum.elim (fun x => decide (x ∈ s)) fun m => m.1.elim) ∧
      (∀ a b, Z.IsLabelledBy a b ↔ ∀ x, b (inl x) = a (inl x)) ∧
      (plainFunctor GaussianInt gaussianUnitI).map
          ((UndottedCob.changeRing (Int.castRingHom GaussianInt) 0).map
            (_root_.BarNatan.flipCircles S s)) =
        (u : GaussianInt) • UndottedDisorientedCob.ofSurface
          (X := (plainFunctor GaussianInt gaussianUnitI).obj ⟨S⟩)
          (Y := (plainFunctor GaussianInt gaussianUnitI).obj ⟨S⟩) Z hZ := by
  obtain ⟨C, m⟩ := S
  obtain rfl : m = (Smoothing.ofCircles C).matching :=
    _root_.BarNatan.OrientedTangleDiagram.matching_eq ⟨C, m⟩ (.ofCircles C)
  exact exists_flipSurface s

end flip

namespace FormalComparison

variable {D : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}
  {κ κ' : FormalComparison (plainFunctor GaussianInt gaussianUnitI) hD}
  {k k' : PointColouring D} {B : Finset (Fin D.numCrossings)}

/-- **The twist at a state** by where two colourings differ is a unit times the identity between
comparisons coloured by them. -/
theorem exists_unit_entry_twistEntry (hδ : D.IsPieceLabelling fun p => k p ^^ k' p)
    (hκ : κ.IsColouredAt k B) (hκ' : κ'.IsColouredAt k' B) :
    ∃ u : GaussianIntˣ, κ.entry κ' ((UndottedCob.changeRing (Int.castRingHom GaussianInt) 0).map
      (twistEntry hD (fun p => k p ^^ k' p) B)) = (u : GaussianInt) • 𝟙 _ := by
  obtain ⟨P, Q, hPQ, -, w, hw⟩ := hκ
  obtain ⟨P', Q', hPQ', ⟨w', hw'⟩, -⟩ := hκ'
  let s := twistCircles hD (fun p => k p ^^ k' p) B
  have hflip : ∃ u : GaussianIntˣ, (plainFunctor GaussianInt gaussianUnitI).map
      ((UndottedCob.changeRing (Int.castRingHom GaussianInt) 0).map
        (_root_.BarNatan.flipCircles (stateSmoothing hD B) s)) ≫ (κ'.iso B).hom ≫ (κ.iso B).inv =
      (u : GaussianInt) • 𝟙 _ := by
    obtain ⟨Z, hZ, u, hsp, hχ, hc, hl, he⟩ := exists_flipSurface_smoothing _ s
    have hlQ : ∀ b : (stateSmoothing hD B).Circle ⊕ Empty → Bool,
        P'.IsLabelledBy b (fun x => b (inl (markCircle hD B x))) :=
      fun b => (hPQ'.isLabelledBy_hom_iff _ _).2 fun _ => rfl
    have hspQ : (P'.stack Q).Spans :=
      (spans_stack_iff hPQ'.spans_hom hPQ.spans_inv).2 fun b hb _ =>
        funext ((hPQ'.isLabelledBy_hom_iff _ b).1 hb)
    have hlab : ∀ a b, (P'.stack Q).IsLabelledBy a b ↔ ∀ x, b (inl x) = a (inl x) := fun a b => by
      rw [isLabelledBy_stack_iff]
      constructor
      · rintro ⟨m, hm, hm'⟩ x
        obtain ⟨p, hp⟩ := closedCircleOf_surjective hD x
        obtain ⟨c, hc'⟩ := exists_liesOn B p
        have e : markCircle hD B (c.map id Prod.fst) = x :=
          (markCircle_map_fst c).trans ((stateCircle_eq hc').trans hp)
        exact (congrArg (fun z => b (inl z)) e).symm.trans
          (((hPQ.isLabelledBy_inv_iff _ _).1 hm' _).symm.trans
            (((hPQ'.isLabelledBy_hom_iff _ _).1 hm _).trans (congrArg (fun z => a (inl z)) e)))
      · exact fun h => ⟨_, hlQ a, (hPQ.isLabelledBy_inv_iff _ _).2 fun x => (h _).symm⟩
    have hcol : (P'.stack Q).IsColouredBy (Sum.elim (fun x => decide (x ∈ s)) fun m => m.1.elim)
        fun _ => false := by
      have h := hPQ'.isColouredBy_hom.xor_label
        (hlQ (Sum.elim (fun x => decide (x ∈ s)) fun m => m.elim))
      have e₁ : (fun x => false ^^ (Sum.elim (fun x => decide (x ∈ s)) fun m => m.elim)
          (x.map id Prod.fst) : (stateSmoothing hD B).Circle ⊕ Empty × Bool → Bool) =
          Sum.elim (fun x => decide (x ∈ s)) fun m => m.1.elim := by
        funext x; rcases x with x | x <;> [exact Bool.false_xor _; exact x.1.elim]
      have e₂ : (fun x => stateColour k' B x ^^
          decide (markCircle hD B (x.map id Prod.fst) ∈ s)) = stateColour k B := by
        funext x
        rw [markCircle_map_fst]
        show (stateColour k' B x ^^ decide (closedCircleOf hD B (exists_point x).choose ∈
          twistCircles hD (fun p => k p ^^ k' p) B)) = _
        rw [show decide (closedCircleOf hD B (exists_point x).choose ∈ twistCircles hD
            (fun p => k p ^^ k' p) B) =
            (k (exists_point x).choose ^^ k' (exists_point x).choose) from
          Bool.eq_iff_iff.2 (decide_eq_true_iff.trans (mem_twistCircles hD hδ _))]
        show (k' (exists_point x).choose ^^
          (k (exists_point x).choose ^^ k' (exists_point x).choose)) =
          k (exists_point x).choose
        cases k (exists_point x).choose <;> cases k' (exists_point x).choose <;> rfl
      exact IsColouredBy.stack ((congrArg₂ P'.IsColouredBy e₁ e₂).mp h) hPQ.isColouredBy_inv
    obtain ⟨v, hv'⟩ := exists_unit_ofSurface_eq_id
      (S := DisorientedSmoothing.ofCircles (stateSmoothing hD B).Circle)
      (rels := dottedNeckRelations GaussianInt gaussianUnitI) (f := Z.stack (P'.stack Q))
      (by decide : (gaussianUnitI : GaussianInt) ^ 2 = -1) subset_rfl
      (hZ.stack (hPQ'.isUndotted_hom.stack hPQ.isUndotted_inv))
      ((spans_stack_iff hsp hspQ).2 fun b hb _ =>
        funext (Sum.rec ((hl _ b).1 hb) isEmptyElim))
      (hc.stack hcol)
      (fun a b => (isLabelledBy_stack_iff.trans
        ⟨fun ⟨m, hm, hm'⟩ x => ((hlab m b).1 hm' x).trans ((hl a m).1 hm x),
          fun h => ⟨a, (hl a a).2 fun _ => rfl, (hlab a b).2 h⟩⟩).trans label_eq_iff)
      (by rw [eulerChar_stack, eulerChar_stack, hχ, hPQ'.eulerChar_hom, hPQ.eulerChar_inv]; rfl)
    have hv : UndottedDisorientedCob.ofSurface (ω := gaussianUnitI)
        (X := (plainFunctor GaussianInt gaussianUnitI).obj ⟨stateSmoothing hD B⟩)
        (Y := (plainFunctor GaussianInt gaussianUnitI).obj ⟨stateSmoothing hD B⟩)
        (Z.stack (P'.stack Q)) (hZ.stack (hPQ'.isUndotted_hom.stack hPQ.isUndotted_inv)) =
        (v : GaussianInt) • 𝟙 _ := Subtype.ext hv'
    refine ⟨u * (w' * w) * v, ?_⟩
    have hcomp : ∀ (X Y W : UndottedDisorientedCob GaussianInt gaussianUnitI)
        (f : DisorientedSurface X.smoothing Y.smoothing)
        (g : DisorientedSurface Y.smoothing W.smoothing) (hf : f.IsUndotted) (hg : g.IsUndotted),
        UndottedDisorientedCob.ofSurface (X := X) (Y := Y) f hf ≫
          UndottedDisorientedCob.ofSurface (Y := W) g hg =
          UndottedDisorientedCob.ofSurface (f.stack g) (hf.stack hg) :=
      fun X Y W f g hf hg => Subtype.ext (DisorientedLocalCob.ofSurface_comp f g)
    rw [Units.val_mul, Units.val_mul, Units.val_mul]
    exact comp_eq_smul_id he hw' hw
      (hcomp ((plainFunctor GaussianInt gaussianUnitI).obj ⟨stateSmoothing hD B⟩)
        ⟨disorientedSmoothing D B, stateShift D B⟩
        ((plainFunctor GaussianInt gaussianUnitI).obj ⟨stateSmoothing hD B⟩) P' Q
        hPQ'.isUndotted_hom hPQ.isUndotted_inv)
      (hcomp ((plainFunctor GaussianInt gaussianUnitI).obj ⟨stateSmoothing hD B⟩)
        ((plainFunctor GaussianInt gaussianUnitI).obj ⟨stateSmoothing hD B⟩)
        ((plainFunctor GaussianInt gaussianUnitI).obj ⟨stateSmoothing hD B⟩) Z (P'.stack Q) hZ
        (hPQ'.isUndotted_hom.stack hPQ.isUndotted_inv)) hv
  obtain ⟨u, hu⟩ := hflip
  obtain ⟨t, ht⟩ : IsUnit (Int.castRingHom GaussianInt (twistSign hD (fun p => k p ^^ k' p) B)) :=
    (Units.isUnit _).map _
  refine ⟨t * u, ?_⟩
  have h : (plainFunctor GaussianInt gaussianUnitI).map
      ((UndottedCob.changeRing (Int.castRingHom GaussianInt) 0).map
        (twistEntry hD (fun p => k p ^^ k' p) B)) =
      (t : GaussianInt) • (plainFunctor GaussianInt gaussianUnitI).map
        ((UndottedCob.changeRing (Int.castRingHom GaussianInt) 0).map
          (_root_.BarNatan.flipCircles (stateSmoothing hD B) s)) := by
    rw [twistEntry, UndottedCob.changeRing_map_smul, (plainFunctor _ _).map_smul, ht]
  unfold FormalComparison.entry
  refine (congrArg (fun z => (κ.iso B).inv ≫ z ≫ (κ'.iso B).hom) h).trans
    ((cancel_mono (κ.iso B).inv).1 ?_)
  refine (congrArg (· ≫ (κ.iso B).inv) ((congrArg (_ ≫ ·) (Linear.smul_comp _ _ _ _ _ _)).trans
    (Linear.comp_smul _ _ _ _ _ _))).trans ?_
  refine (Linear.smul_comp _ _ _ _ _ _).trans ((congrArg (_ • ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans hu)).trans
      ((Linear.comp_smul _ _ _ _ _ _).trans (congrArg (_ • ·) (Category.comp_id _)))))).trans
    ((smul_smul _ _ _).trans ?_))
  rw [← Units.val_mul]
  exact ((Linear.smul_comp _ _ _ _ _ _).trans (congrArg (_ • ·) (Category.id_comp _))).symm

end FormalComparison

end Canon.ClarkMorrisonWalker

end

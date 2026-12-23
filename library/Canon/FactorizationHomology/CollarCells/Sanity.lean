import Canon.FactorizationHomology.CollarCells
import Canon.FactorizationHomology.Coefficient
import Canon.Lemmas.FactorizationHomology.PunctureLift

/-!
# Tests for discs attached along a collar

The plane with the identity as collar is a surface with the interval at `x = +∞` marked.

* The attaching embedding sends the plane below `x = 2` and the disc beyond it, by
  `(x, y) ↦ (exp x + 2, y)`; so the two images are disjoint and the disc is next to the interval.
* Of two multiplied discs the first goes to the left and the second to the right half-plane; of
  two discs the first is attached first; the unit adds an empty disc.
* For every collar the attaching embedding fixes the points off the half-collar and puts the
  surface's part of the collar before `x = 2` and the disc after it; at the puncture of the
  punctured plane the disc is attached in a sector left of the puncture.
* For every collar the first of two attached discs and the surface under it go as under the
  attaching embedding, and the unit keeps the surface by the identity.
* The unit isotopy starts at the identity and ends at the squeezed surface; the associativity
  isotopy starts with the two discs multiplied and ends with the discs attached one by one.
* For every collar both members go to the surface; the attached disc fills exactly the part
  `2 < x` of the collar, up to the interval, and the surface the rest of the open part; the
  disc's component is isotopic to the collar and the surface's to the identity.
* The inclusion of the surface beside a disc hits the first member only, by the identity.
* Halfway through the unit isotopy the point with first coordinate `x` is at the mean of `x` and
  its squeezed value; halfway through the associativity isotopy the second of two discs is at
  the mean of its two positions.
* Each of two multiplied discs lies in the product by an embedding isotopic to the identity, and
  they fill the two half-planes.
* For every collar and at every time, the associativity isotopy fixes the surface off the
  half-collar and keeps the surface and the two discs in order along the collar, and the unit
  isotopy moves the collar along itself towards its squeezed part.
* On the two discs alone the multiplication beside a surface is the multiplication `ℝ² ⊔ ℝ² → ℝ²`
  of the disc algebra; on the surface and the first disc alone, attaching the first of two discs
  is the attaching embedding.
* On a closed half-plane with its boundary line marked, the attached disc comes up to every point
  of the line and the rest of the surface to none.
-/

namespace CollarCellsSanity

universe u

open CategoryTheory FactorizationHomology FactorizationHomology.Surface IncreasingMap
open InfinityCat InfinityCat.OperadicNerve FactorizationHomology.Mfld2Op

noncomputable section

/-- The identity of the plane marks the interval at the end `x = +∞`. -/
theorem proper_id : IsProperAtEnd (𝟙 (Surface.plane.{u} false)) := fun t => by
  rw [show Hom.toContinuousMap (𝟙 (Surface.plane.{u} false)) ''
      {p | t ≤ ModelDisk.toPlane p 0} = {p | t ≤ ModelDisk.toPlane p 0} from Set.image_id _]
  exact isClosed_le continuous_const ((continuous_apply (0 : Fin 2)).comp
    ((PiLp.continuous_ofLp 2 _).comp ModelDisk.continuous_toPlane))

/-- The first coordinate of a pushed point of the plane. -/
theorem toPlane_push_id (β : IncreasingMap) (hβ : β.FixesNonpos) (p : Surface.plane.{u} false) :
    ModelDisk.toPlane (Hom.toContinuousMap (push (𝟙 _) proper_id β hβ) p) 0 =
      β (ModelDisk.toPlane p 0) := by
  rw [show push (𝟙 (Surface.plane.{u} false)) proper_id β hβ = planeProd β IncreasingMap.id from
    ((Category.id_comp _).symm.trans (comp_push _ proper_id β hβ)).trans (Category.comp_id _)]
  rfl

/-- The attaching embedding of the plane and a disc. -/
theorem attachHom_coordinates :
    ∃ (f g : Surface.plane.{u} false ⟶ Surface.plane.{u} false),
      (attachHom (𝟙 _) proper_id).1 (0 : Fin 2) = Sum.inr ⟨0, f⟩ ∧
        (attachHom (𝟙 _) proper_id).1 (1 : Fin 2) = Sum.inr ⟨0, g⟩ ∧
          ∀ p, ModelDisk.toPlane (Hom.toContinuousMap f p) 0 < 2 ∧
            ModelDisk.toPlane (Hom.toContinuousMap g p) 0 =
              Real.exp (ModelDisk.toPlane p 0) + 2 ∧
            ModelDisk.toPlane (Hom.toContinuousMap g p) 1 = ModelDisk.toPlane p 1 :=
  ⟨push (𝟙 _) proper_id squeeze fixesNonpos_squeeze,
    planeProd beyond IncreasingMap.id ≫ 𝟙 _, rfl, rfl, fun p =>
      ⟨(toPlane_push_id squeeze fixesNonpos_squeeze p).trans_lt (squeeze_lt _), rfl, rfl⟩⟩

/-- The multiplication keeps the surface and puts the first disc on the left of the second. -/
theorem attachMulHom_coordinates (S : Surface.{u} false) :
    ∃ (f g : Surface.plane.{u} false ⟶ Surface.plane.{u} false),
      (attachMulHom S).1 (0 : Fin 3) = Sum.inr ⟨0, 𝟙 S⟩ ∧
      (attachMulHom S).1 (1 : Fin 3) = Sum.inr ⟨1, f⟩ ∧
        (attachMulHom S).1 (2 : Fin 3) = Sum.inr ⟨1, g⟩ ∧
          ∀ p, ModelDisk.toPlane (Hom.toContinuousMap f p) 0 < 0 ∧
            0 < ModelDisk.toPlane (Hom.toContinuousMap g p) 0 :=
  ⟨planeProd negExp IncreasingMap.id, planeProd exp IncreasingMap.id, rfl, rfl, rfl,
    fun _ => ⟨negExp_neg _, IncreasingMap.exp_pos _⟩⟩

/-- The first of two discs is attached and the second kept; the unit adds no disc. -/
theorem attachLeftHom_besideDiskHom :
    (∃ g : Surface.plane.{u} false ⟶ Surface.plane.{u} false,
      (attachLeftHom (𝟙 _) proper_id).1 (1 : Fin 3) = Sum.inr ⟨0, g⟩ ∧
        (attachLeftHom (𝟙 _) proper_id).1 (2 : Fin 3) =
          Sum.inr ⟨1, 𝟙 (Surface.plane.{u} false)⟩ ∧
        ∀ p, 2 < ModelDisk.toPlane (Hom.toContinuousMap g p) 0) ∧
      Fam.Hom.index (besideDiskHom (Surface.plane.{u} false)) = fun _ => some 0 :=
  ⟨⟨planeProd beyond IncreasingMap.id ≫ 𝟙 _, rfl, rfl, fun _ => two_lt_beyond _⟩, rfl⟩

/-- For every collar the first of two attached discs and the surface under it go as under the
attaching embedding, and the second disc stays where it is. -/
theorem attachLeftHom_eq_attachHom {S : Surface.{u} false} (c : Surface.plane.{u} false ⟶ S)
    (hc : IsProperAtEnd c) :
    ∃ (f : S ⟶ S) (g : Surface.plane.{u} false ⟶ S),
      (attachHom c hc).1 (0 : Fin 2) = Sum.inr ⟨0, f⟩ ∧
      (attachHom c hc).1 (1 : Fin 2) = Sum.inr ⟨0, g⟩ ∧
      (attachLeftHom c hc).1 (0 : Fin 3) = Sum.inr ⟨0, f⟩ ∧
      (attachLeftHom c hc).1 (1 : Fin 3) = Sum.inr ⟨0, g⟩ ∧
      (attachLeftHom c hc).1 (2 : Fin 3) = Sum.inr ⟨1, 𝟙 (Surface.plane.{u} false)⟩ :=
  ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩

/-- The unit keeps every surface by the identity. -/
theorem besideDiskHom_component (S : Surface.{u} false) :
    (besideDiskHom S).1 (0 : Fin 1) = Sum.inr ⟨0, 𝟙 S⟩ :=
  rfl

/-- The unit isotopy starts at the identity, so the origin of its path moves no point of the
plane, and it ends with the plane squeezed below `x = 2`. -/
theorem attachUnitPath_ends :
    (∃ f : Surface.plane.{u} false ⟶ Surface.plane.{u} false,
      (attachUnitPath (𝟙 _) proper_id 0).1 (0 : Fin 1) = Sum.inr ⟨0, f⟩ ∧
        ∀ p, ModelDisk.toPlane (Hom.toContinuousMap f p) 0 = ModelDisk.toPlane p 0) ∧
      ∃ f : Surface.plane.{u} false ⟶ Surface.plane.{u} false,
        (attachUnitPath (𝟙 _) proper_id 1).1 (0 : Fin 1) = Sum.inr ⟨0, f⟩ ∧
          ∀ p, ModelDisk.toPlane (Hom.toContinuousMap f p) 0 < 2 :=
  ⟨⟨push (𝟙 _) proper_id (mix 0 IncreasingMap.id squeeze)
      (fixesNonpos_id.mix fixesNonpos_squeeze _), rfl, fun p =>
    (toPlane_push_id _ _ p).trans (by rw [mix_zero]; rfl)⟩,
    push (𝟙 _) proper_id (mix 1 IncreasingMap.id squeeze)
      (fixesNonpos_id.mix fixesNonpos_squeeze _), rfl, fun p =>
    (toPlane_push_id _ _ p).trans_lt (by rw [mix_one]; exact squeeze_lt _)⟩

/-- The associativity isotopy starts with the two discs multiplied, the second in the right
half of the attached disc, and ends with the second disc attached by itself. -/
theorem attachAssocPath_ends :
    (∃ g : Surface.plane.{u} false ⟶ Surface.plane.{u} false,
      (attachAssocPath (𝟙 _) proper_id 0).1 (2 : Fin 3) = Sum.inr ⟨0, g⟩ ∧
        ∀ p, ModelDisk.toPlane (Hom.toContinuousMap g p) 0 =
          Real.exp (Real.exp (ModelDisk.toPlane p 0)) + 2) ∧
      ∃ g : Surface.plane.{u} false ⟶ Surface.plane.{u} false,
        (attachAssocPath (𝟙 _) proper_id 1).1 (2 : Fin 3) = Sum.inr ⟨0, g⟩ ∧
          ∀ p, ModelDisk.toPlane (Hom.toContinuousMap g p) 0 =
            Real.exp (ModelDisk.toPlane p 0) + 2 :=
  ⟨⟨planeProd (mix 0 (exp.comp beyond) beyond) IncreasingMap.id ≫ 𝟙 _, rfl, fun p => by
      rw [mix_zero]; rfl⟩,
    planeProd (mix 1 (exp.comp beyond) beyond) IncreasingMap.id ≫ 𝟙 _, rfl, fun p => by
      rw [mix_one]; rfl⟩

/-- For every collar of every surface the attaching embedding fixes the points off the half-collar,
and in the collar it puts the surface before `x = 2` and the disc beyond it. -/
theorem attachHom_collar {S : Surface.{u} false} (c : Surface.plane.{u} false ⟶ S)
    (hc : IsProperAtEnd c) :
    ∃ (f : S ⟶ S) (g : Surface.plane.{u} false ⟶ S),
      (attachHom c hc).1 (0 : Fin 2) = Sum.inr ⟨0, f⟩ ∧
      (attachHom c hc).1 (1 : Fin 2) = Sum.inr ⟨0, g⟩ ∧
      (∀ q, q ∉ Hom.toContinuousMap c '' {p | 0 ≤ ModelDisk.toPlane p 0} →
        Hom.toContinuousMap f q = q) ∧
      ∀ p, ∃ q q', Hom.toContinuousMap f (Hom.toContinuousMap c p) = Hom.toContinuousMap c q ∧
        ModelDisk.toPlane q 0 < 2 ∧
        Hom.toContinuousMap g p = Hom.toContinuousMap c q' ∧ 2 < ModelDisk.toPlane q' 0 :=
  ⟨push c hc squeeze fixesNonpos_squeeze, planeProd beyond IncreasingMap.id ≫ c, rfl, rfl,
    fun _ hq => extend_of_notMem c _ _ _ _ hq, fun p =>
      ⟨Hom.toContinuousMap (planeProd squeeze IncreasingMap.id) p,
        Hom.toContinuousMap (planeProd beyond IncreasingMap.id) p,
        extend_apply c _ _ _ _ p, squeeze_lt _, rfl, two_lt_beyond _⟩⟩

/-- A second surface: the punctured plane, with a collar at the puncture.  The disc is attached
in the sector left of the puncture. -/
theorem attachHom_puncture :
    ∃ (S : Surface.{u} false) (j : S ⟶ Surface.plane.{u} false)
      (c : Surface.plane.{u} false ⟶ S) (hc : IsProperAtEnd c)
      (g : Surface.plane.{u} false ⟶ S),
      Set.range (Hom.toContinuousMap j) = {ModelDisk.ofPlane 0}ᶜ ∧
      (attachHom c hc).1 (1 : Fin 2) = Sum.inr ⟨0, g⟩ ∧
      ∀ p, ModelDisk.toPlane (Hom.toContinuousMap (g ≫ j) p) 0 < 0 := by
  let P := Surface.plane.{u} false
  let U : TopologicalSpace.Opens P := ⟨{ModelDisk.ofPlane 0}ᶜ, isClosed_singleton.isOpen_compl⟩
  have hr : Set.range ((Surface.forget false).map (P.ofRestrict U)) =
      {(Surface.forget false).map (𝟙 P) (ModelDisk.ofPlane 0)}ᶜ := Subtype.range_coe
  obtain ⟨c, hc⟩ := exists_comp_eq_of_range_subset (P.ofRestrict U) (punctureMap ≫ 𝟙 P)
    (range_comp_subset hr punctureMap punctureMap_ne_zero)
  refine ⟨P.restrict U, P.ofRestrict U, c, isProperAtEnd_of_comp_eq hr hc,
    planeProd beyond IncreasingMap.id ≫ c, Subtype.range_coe, rfl, fun p => ?_⟩
  rw [Category.assoc, hc, Category.comp_id]
  exact toPlane_punctureMap_zero_neg _

/-- Attaching the empty disc keeps the whole surface: every point goes to a point of the surface,
and the points off the half-collar stay. -/
theorem besideDiskHom_then_attach {S : Surface.{u} false} (c : Surface.plane.{u} false ⟶ S)
    (hc : IsProperAtEnd c) :
    ∃ f : S ⟶ S, (besideDiskHom S ≫ attachHom c hc).1 (0 : Fin 1) = Sum.inr ⟨0, f⟩ ∧
      ∀ q, q ∉ Hom.toContinuousMap c '' {p | 0 ≤ ModelDisk.toPlane p 0} →
        Hom.toContinuousMap f q = q := by
  refine ⟨push c hc squeeze fixesNonpos_squeeze, ?_, fun _ hq => extend_of_notMem c _ _ _ _ hq⟩
  rw [besideDiskHom_comp_attachHom]
  rfl

/-- Halfway through the unit isotopy. -/
theorem attachUnitPath_half :
    ∃ f : Surface.plane.{u} false ⟶ Surface.plane.{u} false,
      (attachUnitPath (𝟙 _) proper_id ⟨1 / 2, by norm_num⟩).1 (0 : Fin 1) = Sum.inr ⟨0, f⟩ ∧
        ∀ p, ModelDisk.toPlane (Hom.toContinuousMap f p) 0 =
          (1 / 2 : ℝ) * ModelDisk.toPlane p 0 + (1 / 2) * squeeze (ModelDisk.toPlane p 0) :=
  ⟨push (𝟙 _) proper_id (mix ⟨1 / 2, by norm_num⟩ IncreasingMap.id squeeze)
      (fixesNonpos_id.mix fixesNonpos_squeeze _), rfl, fun p =>
    (toPlane_push_id _ _ p).trans (by
      change (1 - (1 / 2 : ℝ)) * _ + 1 / 2 * _ = _
      norm_num)⟩

/-- Halfway through the associativity isotopy. -/
theorem attachAssocPath_half :
    ∃ g : Surface.plane.{u} false ⟶ Surface.plane.{u} false,
      (attachAssocPath (𝟙 _) proper_id ⟨1 / 2, by norm_num⟩).1 (2 : Fin 3) = Sum.inr ⟨0, g⟩ ∧
        ∀ p, ModelDisk.toPlane (Hom.toContinuousMap g p) 0 =
          (1 / 2 : ℝ) * (Real.exp (Real.exp (ModelDisk.toPlane p 0)) + 2) +
            (1 / 2) * (Real.exp (ModelDisk.toPlane p 0) + 2) :=
  ⟨planeProd (mix ⟨1 / 2, by norm_num⟩ (exp.comp beyond) beyond) IncreasingMap.id ≫ 𝟙 _, rfl,
    fun p => by
      change (1 - (1 / 2 : ℝ)) * _ + 1 / 2 * _ = _
      norm_num
      rfl⟩

/-- The attached disc fills exactly the part `2 < x` of every collar and the pushed surface
meets the collar exactly in the values of the squeeze. -/
theorem attachHom_range {S : Surface.{u} false} (c : Surface.plane.{u} false ⟶ S)
    (hc : IsProperAtEnd c) :
    ∃ (f : S ⟶ S) (g : Surface.plane.{u} false ⟶ S),
      (attachHom c hc).1 (0 : Fin 2) = Sum.inr ⟨0, f⟩ ∧
      (attachHom c hc).1 (1 : Fin 2) = Sum.inr ⟨0, g⟩ ∧
      (∀ p, Hom.toContinuousMap c p ∈ Set.range (Hom.toContinuousMap g) ↔
        2 < ModelDisk.toPlane p 0) ∧
      ∀ p, Hom.toContinuousMap c p ∈ Set.range (Hom.toContinuousMap f) ↔
        ModelDisk.toPlane p 0 ∈ Set.range squeeze := by
  refine ⟨push c hc squeeze fixesNonpos_squeeze, planeProd beyond IncreasingMap.id ≫ c, rfl, rfl,
    fun p => ⟨?_, fun h => ?_⟩, fun p => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨p', hp'⟩
    rw [← Hom.injective c hp']
    exact two_lt_beyond _
  · refine ⟨ModelDisk.ofPlane !₂[Real.log (ModelDisk.toPlane p 0 - 2), ModelDisk.toPlane p 1],
      congrArg (Hom.toContinuousMap c) ?_⟩
    have e : ModelDisk.toPlane (Hom.toContinuousMap (planeProd beyond IncreasingMap.id)
        (ModelDisk.ofPlane !₂[Real.log (ModelDisk.toPlane p 0 - 2), ModelDisk.toPlane p 1])) =
        ModelDisk.toPlane p :=
      PiLp.ext (Fin.forall_fin_two.2 ⟨(congrArg (· + (2 : ℝ))
        (Real.exp_log (show (0 : ℝ) < ModelDisk.toPlane p 0 - 2 by linarith))).trans
          (sub_add_cancel _ _), rfl⟩)
    exact (ModelDisk.ofPlane_toPlane _).symm.trans
      ((congrArg ModelDisk.ofPlane e).trans (ModelDisk.ofPlane_toPlane p))
  · rintro ⟨q, hq⟩
    obtain ⟨p', rfl⟩ : q ∈ Set.range (Hom.toContinuousMap c) := by
      by_contra h
      exact h ⟨p, hq.symm.trans (extend_of_notMem c _ _ _ _ fun h' =>
        h (Set.image_subset_range _ _ h'))⟩
    exact ⟨ModelDisk.toPlane p' 0, congrArg (fun r => ModelDisk.toPlane r 0)
      (Hom.injective c ((extend_apply c _ _ _ _ p').symm.trans hq))⟩
  · obtain ⟨x, hx⟩ := h
    refine ⟨Hom.toContinuousMap c (ModelDisk.ofPlane !₂[x, ModelDisk.toPlane p 1]), ?_⟩
    refine (extend_apply c _ _ _ _ _).trans (congrArg _ ?_)
    have e : ModelDisk.toPlane (Hom.toContinuousMap (planeProd squeeze IncreasingMap.id)
        (ModelDisk.ofPlane !₂[x, ModelDisk.toPlane p 1])) = ModelDisk.toPlane p :=
      PiLp.ext (Fin.forall_fin_two.2 ⟨hx, rfl⟩)
    exact (ModelDisk.ofPlane_toPlane _).symm.trans
      ((congrArg ModelDisk.ofPlane e).trans (ModelDisk.ofPlane_toPlane p))

/-- Both members go to the surface. -/
theorem attachHom_index {S : Surface.{u} false} (c : Surface.plane.{u} false ⟶ S)
    (hc : IsProperAtEnd c) :
    Fam.Hom.index (attachHom c hc) = fun _ => some 0 := by
  funext i
  fin_cases i <;> rfl

/-- The surface's component is isotopic to the identity and the disc's to the collar, so that
the surface with the disc attached is the surface again. -/
theorem attachHom_isotopic {S : Surface.{u} false} (c : Surface.plane.{u} false ⟶ S)
    (hc : IsProperAtEnd c) :
    ∃ (f : S ⟶ S) (g : Surface.plane.{u} false ⟶ S),
      (attachHom c hc).1 (0 : Fin 2) = Sum.inr ⟨0, f⟩ ∧
      (attachHom c hc).1 (1 : Fin 2) = Sum.inr ⟨0, g⟩ ∧
      Nonempty (Path (𝟙 S) f) ∧ Nonempty (Path c g) :=
  ⟨push c hc squeeze fixesNonpos_squeeze, planeProd beyond IncreasingMap.id ≫ c, rfl, rfl,
    ⟨{ toFun := fun t => push c hc (mix t IncreasingMap.id squeeze)
         (fixesNonpos_id.mix fixesNonpos_squeeze t)
       continuous_toFun := continuous_push c hc _ (fixesNonpos_id.mix fixesNonpos_squeeze)
         (continuous_mix IncreasingMap.id squeeze)
       source' := (push_congr c hc (mix_zero _ _) _ fixesNonpos_id).trans (push_id c hc)
       target' := push_congr c hc (mix_one _ _) _ _ }⟩,
    ⟨{ toFun := fun t => planeProd (mix t IncreasingMap.id beyond) IncreasingMap.id ≫ c
       continuous_toFun := continuous_planeProd_mix_comp c IncreasingMap.id beyond
       source' := by rw [mix_zero, planeProd_id, Category.id_comp]
       target' := by rw [mix_one] }⟩⟩

/-- Over the inclusion beside a disc the attachment is the surface's component alone. -/
theorem besideDiskHom_index (S : Surface.{u} false) :
    Fam.Hom.index (besideDiskHom S) = (fun _ => some 0) ∧
      ∀ j, Fam.Hom.index (besideDiskHom S) j ≠ some 1 :=
  ⟨rfl, fun _ h => absurd (Option.some.inj h) (show (0 : Fin 2) ≠ 1 by decide)⟩

/-- The product of two discs keeps the surface as the first member and puts both discs in the
second. -/
theorem attachMulHom_index (S : Surface.{u} false) :
    Fam.Hom.index (attachMulHom S) = ![some 0, some 1, some 1] := by
  funext i
  fin_cases i <;> rfl

/-- Each of the two discs lies in their product by an embedding isotopic to the identity, so that
the product with an empty disc on either side is the other disc up to isotopy. -/
theorem attachMulHom_isotopic (S : Surface.{u} false) :
    ∃ f g : Surface.plane.{u} false ⟶ Surface.plane.{u} false,
      (attachMulHom S).1 (1 : Fin 3) = Sum.inr ⟨1, f⟩ ∧
      (attachMulHom S).1 (2 : Fin 3) = Sum.inr ⟨1, g⟩ ∧
      Nonempty (Path (𝟙 (Surface.plane.{u} false)) f) ∧
      Nonempty (Path (𝟙 (Surface.plane.{u} false)) g) := by
  have key (a : IncreasingMap) : Nonempty (Path (𝟙 (Surface.plane.{u} false))
      (planeProd a IncreasingMap.id)) :=
    ⟨{  toFun := fun t => planeProd (mix t IncreasingMap.id a) IncreasingMap.id
        continuous_toFun := continuous_planeProd _ _ (continuous_mix _ _) continuous_snd
        source' := by rw [mix_zero, planeProd_id]
        target' := by rw [mix_one] }⟩
  exact ⟨planeProd negExp IncreasingMap.id, planeProd exp IncreasingMap.id, rfl, rfl, key _, key _⟩

/-- A point whose first coordinate is a value of `a` is in the image of the plane under
`(x, y) ↦ (a x, y)`. -/
theorem mem_range_planeProd (a : IncreasingMap) {x : ℝ} {p : Surface.plane.{u} false}
    (h : a x = ModelDisk.toPlane p 0) :
    p ∈ Set.range (Hom.toContinuousMap (planeProd.{u} a IncreasingMap.id)) := by
  have e : ModelDisk.toPlane (Hom.toContinuousMap (planeProd a IncreasingMap.id)
      (ModelDisk.ofPlane !₂[x, ModelDisk.toPlane p 1])) = ModelDisk.toPlane p :=
    PiLp.ext (Fin.forall_fin_two.2 ⟨h, rfl⟩)
  exact ⟨_, (ModelDisk.ofPlane_toPlane _).symm.trans
    ((congrArg ModelDisk.ofPlane e).trans (ModelDisk.ofPlane_toPlane p))⟩

/-- The map `(x, y) ↦ (-exp (-x), y)` takes the plane onto the left half-plane. -/
theorem range_planeProd_negExp :
    Set.range (Hom.toContinuousMap (planeProd.{u} negExp IncreasingMap.id)) =
      {p | ModelDisk.toPlane p 0 < 0} := by
  refine Set.ext fun p => ⟨?_, fun h => ?_⟩
  · rintro ⟨q, rfl⟩
    exact negExp_neg _
  · refine mem_range_planeProd negExp (x := -Real.log (-ModelDisk.toPlane p 0)) ?_
    show -Real.exp (- -Real.log (-ModelDisk.toPlane p 0)) = _
    rw [neg_neg, Real.exp_log (neg_pos.2 h), neg_neg]

/-- The two multiplied discs fill the left and the right half-plane. -/
theorem attachMulHom_range (S : Surface.{u} false) :
    ∃ f g : Surface.plane.{u} false ⟶ Surface.plane.{u} false,
      (attachMulHom S).1 (1 : Fin 3) = Sum.inr ⟨1, f⟩ ∧
      (attachMulHom S).1 (2 : Fin 3) = Sum.inr ⟨1, g⟩ ∧
      Set.range (Hom.toContinuousMap f) = {p | ModelDisk.toPlane p 0 < 0} ∧
      Set.range (Hom.toContinuousMap g) = {p | 0 < ModelDisk.toPlane p 0} := by
  refine ⟨_, _, rfl, rfl, range_planeProd_negExp, Set.ext fun p => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨q, rfl⟩
    exact IncreasingMap.exp_pos _
  · exact mem_range_planeProd exp (x := Real.log (ModelDisk.toPlane p 0)) (Real.exp_log h)

/-- Attaching the first of two discs puts it in the surface and leaves the second a member of its
own. -/
theorem attachLeftHom_index {S : Surface.{u} false} (c : Surface.plane.{u} false ⟶ S)
    (hc : IsProperAtEnd c) :
    Fam.Hom.index (attachLeftHom c hc) = ![some 0, some 0, some 1] := by
  funext i
  fin_cases i <;> rfl

/-- The inclusion of the two discs beside the surface `S`. -/
def twoDisksIncl (S : Surface.{u} false) :
    Fam.copies (Surface.forget.{u} false) (Surface.continuous_comp.{u} false) 2
      (Surface.plane.{u} false) ⟶ withTwoDisks S :=
  Fam.Hom.ofIndexed (Y := withTwoDisks S) ![1, 2]
    (fun i => match i with
      | 0 => 𝟙 _
      | 1 => 𝟙 _)
    (fun _ => Surface.injective_forget_false_map _) fun i i' h _ _ => by
      obtain ⟨rfl, rfl⟩ := Disk2Op.fin_two_lt h
      exact Fam.sigma_mk_ne_of_fst (show (1 : Fin 3) ≠ 2 by decide) _ _

/-- The inclusion of the surface `S` and the first of the two discs beside it. -/
def withFirstDiskIncl (S : Surface.{u} false) : withDisk S ⟶ withTwoDisks S :=
  Fam.Hom.ofIndexed (X := withDisk S) (Y := withTwoDisks S) ![0, 1]
    (fun i => match i with
      | 0 => 𝟙 _
      | 1 => 𝟙 _)
    (fun _ => Surface.injective_forget_false_map _) fun i i' h _ _ => by
      obtain ⟨rfl, rfl⟩ := Disk2Op.fin_two_lt h
      exact Fam.sigma_mk_ne_of_fst (show (0 : Fin 3) ≠ 1 by decide) _ _

/-- On the two discs alone, the multiplication beside a surface is the multiplication
`ℝ² ⊔ ℝ² → ℝ²` of the disc algebra. -/
theorem twoDisksIncl_comp_attachMulHom (S : Surface.{u} false) :
    twoDisksIncl S ≫ attachMulHom S =
      Disk2Op.mulMap.toHom ≫ Fam.memberIncl (withDisk S) 1 :=
  Subtype.ext (funext fun i => by fin_cases i <;> rfl)

/-- On the surface and the first disc alone, attaching the first of two discs is the attaching
embedding `S ⊔ ℝ² → S` of the collar. -/
theorem withFirstDiskIncl_comp_attachLeftHom {S : Surface.{u} false}
    (c : Surface.plane.{u} false ⟶ S) (hc : IsProperAtEnd c) :
    withFirstDiskIncl S ≫ attachLeftHom c hc = attachHom c hc ≫ Fam.memberIncl (withDisk S) 0 :=
  Subtype.ext (funext fun i => by fin_cases i <;> rfl)

/-- A surface with boundary: the closed half-plane `x ≤ 0` with the line `x = 0` marked.  Its
interior is the plane, by `j : (x, y) ↦ (-exp (-x), y)`, and the end of the collar is the line: the
attached disc comes up to every point of the line, the pushed surface to none. -/
theorem attachLeftHom_boundary :
    ∃ j f g : Surface.plane.{u} false ⟶ Surface.plane.{u} false,
      Set.range (Hom.toContinuousMap j) = {p | ModelDisk.toPlane p 0 < 0} ∧
      (attachLeftHom (𝟙 _) proper_id).1 (0 : Fin 3) = Sum.inr ⟨0, f⟩ ∧
      (attachLeftHom (𝟙 _) proper_id).1 (1 : Fin 3) = Sum.inr ⟨0, g⟩ ∧
      {p | ModelDisk.toPlane p 0 = 0} ⊆ closure (Set.range (Hom.toContinuousMap (g ≫ j))) ∧
      Disjoint {p | ModelDisk.toPlane p 0 = 0}
        (closure (Set.range (Hom.toContinuousMap (f ≫ j)))) := by
  refine ⟨planeProd negExp IncreasingMap.id, push (𝟙 _) proper_id squeeze fixesNonpos_squeeze,
    planeProd beyond IncreasingMap.id ≫ 𝟙 _, range_planeProd_negExp, rfl, rfl,
    fun p hp => ?_, Set.disjoint_left.2 fun p hp hp' => ?_⟩
  · -- the points `(t, y)`, `-exp (-2) < t < 0`, lie in the disc and tend to `(0, y)`
    have hc : Continuous fun t : ℝ => ModelDisk.ofPlane.{u} !₂[t, ModelDisk.toPlane p 1] :=
      ModelDisk.continuous_ofPlane.comp ((PiLp.continuous_toLp 2 _).comp
        (continuous_pi (Fin.forall_fin_two.2 ⟨continuous_id, continuous_const⟩)))
    have hp0 : ModelDisk.toPlane p 0 = 0 := hp
    have e : !₂[(0 : ℝ), ModelDisk.toPlane p 1] = ModelDisk.toPlane p :=
      PiLp.ext (Fin.forall_fin_two.2 ⟨hp0.symm, rfl⟩)
    have h0 : ModelDisk.ofPlane.{u} !₂[(0 : ℝ), ModelDisk.toPlane p 1] = p := by
      rw [e, ModelDisk.ofPlane_toPlane]
    refine mem_closure_of_tendsto (b := nhdsWithin (0 : ℝ) (Set.Iio 0))
      ((hc.tendsto' 0 p h0).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT (show -Real.exp (-2) < 0 from neg_neg_of_pos (Real.exp_pos _))]
      with t ht
    have h2 : 2 < -Real.log (-t) := by
      have := (Real.log_lt_iff_lt_exp (neg_pos.2 ht.2)).2 (neg_lt.1 ht.1)
      linarith
    refine mem_range_planeProd (beyond.comp negExp) (x := Real.log (-Real.log (-t) - 2)) ?_
    show -Real.exp (-(Real.exp (Real.log (-Real.log (-t) - 2)) + 2)) = t
    rw [Real.exp_log (by linarith), sub_add_cancel, neg_neg, Real.exp_log (neg_pos.2 ht.2), neg_neg]
  · have hcl : IsClosed {q : Surface.plane.{u} false | ModelDisk.toPlane q 0 ≤ -Real.exp (-2)} :=
      isClosed_le ((continuous_apply (0 : Fin 2)).comp
        ((PiLp.continuous_ofLp 2 _).comp ModelDisk.continuous_toPlane)) continuous_const
    have h : ModelDisk.toPlane p 0 ≤ -Real.exp (-2) := by
      refine closure_minimal ?_ hcl hp'
      rintro _ ⟨q, rfl⟩
      show -Real.exp (-ModelDisk.toPlane (Hom.toContinuousMap (push (𝟙 _) proper_id squeeze
        fixesNonpos_squeeze) q) 0) ≤ -Real.exp (-2)
      rw [toPlane_push_id]
      exact neg_le_neg (Real.exp_le_exp.2 (neg_le_neg (squeeze_lt _).le))
    rw [show ModelDisk.toPlane p 0 = 0 from hp] at h
    exact absurd h (not_le.2 (neg_neg_of_pos (Real.exp_pos _)))

/-- At every time of the associativity isotopy and for every collar, the surface is fixed off the
half-collar, and in the collar the surface, the first disc and the second disc lie one beyond the
other, in this order. -/
theorem attachAssocPath_order {S : Surface.{u} false} (c : Surface.plane.{u} false ⟶ S)
    (hc : IsProperAtEnd c) (t : unitInterval) :
    ∃ (f : S ⟶ S) (g₁ g₂ : Surface.plane.{u} false ⟶ S),
      (attachAssocPath c hc t).1 (0 : Fin 3) = Sum.inr ⟨0, f⟩ ∧
      (attachAssocPath c hc t).1 (1 : Fin 3) = Sum.inr ⟨0, g₁⟩ ∧
      (attachAssocPath c hc t).1 (2 : Fin 3) = Sum.inr ⟨0, g₂⟩ ∧
      (∀ q, q ∉ Hom.toContinuousMap c '' {p | 0 ≤ ModelDisk.toPlane p 0} →
        Hom.toContinuousMap f q = q) ∧
      ∀ p p₁ p₂, ∃ q q₁ q₂, Hom.toContinuousMap f (Hom.toContinuousMap c p) =
          Hom.toContinuousMap c q ∧
        Hom.toContinuousMap g₁ p₁ = Hom.toContinuousMap c q₁ ∧
        Hom.toContinuousMap g₂ p₂ = Hom.toContinuousMap c q₂ ∧
        ModelDisk.toPlane q 0 < ModelDisk.toPlane q₁ 0 ∧
        ModelDisk.toPlane q₁ 0 < ModelDisk.toPlane q₂ 0 :=
  ⟨push c hc (mix t squeeze (squeeze.comp squeeze))
      (fixesNonpos_squeeze.mix (fixesNonpos_squeeze.comp fixesNonpos_squeeze) t),
    planeProd (mix t (negExp.comp beyond) (beyond.comp squeeze)) IncreasingMap.id ≫ c,
    planeProd (mix t (exp.comp beyond) beyond) IncreasingMap.id ≫ c, rfl, rfl, rfl,
    fun _ hq => extend_of_notMem c _ _ _ _ hq, fun p p₁ p₂ =>
      ⟨Hom.toContinuousMap (planeProd (mix t squeeze (squeeze.comp squeeze)) IncreasingMap.id) p,
        Hom.toContinuousMap (planeProd (mix t (negExp.comp beyond) (beyond.comp squeeze))
          IncreasingMap.id) p₁,
        Hom.toContinuousMap (planeProd (mix t (exp.comp beyond) beyond) IncreasingMap.id) p₂,
        extend_apply c _ _ _ _ p, rfl, rfl, (attachAssoc_lt t _ _).1, (attachAssoc_lt t _ _).2⟩⟩

/-- The first of the two discs in the associativity isotopy: at the start it fills the part
`2 < x < 3` of the plane, by `x ↦ exp (-exp (-x)) + 2`, and at the end it has been pushed with the
surface below `x = 2`. -/
theorem attachAssocPath_first :
    (∃ g : Surface.plane.{u} false ⟶ Surface.plane.{u} false,
      (attachAssocPath (𝟙 _) proper_id 0).1 (1 : Fin 3) = Sum.inr ⟨0, g⟩ ∧
        ∀ p, ModelDisk.toPlane (Hom.toContinuousMap g p) 0 =
          Real.exp (-Real.exp (-ModelDisk.toPlane p 0)) + 2) ∧
      ∃ g : Surface.plane.{u} false ⟶ Surface.plane.{u} false,
        (attachAssocPath (𝟙 _) proper_id 1).1 (1 : Fin 3) = Sum.inr ⟨0, g⟩ ∧
          ∀ p, ModelDisk.toPlane (Hom.toContinuousMap g p) 0 < 2 :=
  ⟨⟨planeProd (mix 0 (negExp.comp beyond) (beyond.comp squeeze)) IncreasingMap.id ≫ 𝟙 _, rfl,
      fun p => by rw [mix_zero]; rfl⟩,
    planeProd (mix 1 (negExp.comp beyond) (beyond.comp squeeze)) IncreasingMap.id ≫ 𝟙 _, rfl,
      fun p => by rw [mix_one]; exact squeeze_lt _⟩

/-- At every time of the unit isotopy and for every collar, the surface is fixed off the
half-collar and on the part `x ≤ 0` of the collar, and the point of the collar with first coordinate
`x` has moved to `(1 - t) x + t (squeeze x)`, with the same second coordinate. -/
theorem attachUnitPath_collar {S : Surface.{u} false} (c : Surface.plane.{u} false ⟶ S)
    (hc : IsProperAtEnd c) (t : unitInterval) :
    ∃ f : S ⟶ S, (attachUnitPath c hc t).1 (0 : Fin 1) = Sum.inr ⟨0, f⟩ ∧
      (∀ q, q ∉ Hom.toContinuousMap c '' {p | 0 ≤ ModelDisk.toPlane p 0} →
        Hom.toContinuousMap f q = q) ∧
      ∀ p, ∃ q, Hom.toContinuousMap f (Hom.toContinuousMap c p) = Hom.toContinuousMap c q ∧
        ModelDisk.toPlane q 0 =
          (1 - (t : ℝ)) * ModelDisk.toPlane p 0 + t * squeeze (ModelDisk.toPlane p 0) ∧
        ModelDisk.toPlane q 1 = ModelDisk.toPlane p 1 :=
  ⟨push c hc (mix t IncreasingMap.id squeeze) (fixesNonpos_id.mix fixesNonpos_squeeze t), rfl,
    fun _ hq => extend_of_notMem c _ _ _ _ hq, fun p =>
      ⟨Hom.toContinuousMap (planeProd (mix t IncreasingMap.id squeeze) IncreasingMap.id) p,
        extend_apply c _ _ _ _ p, rfl, rfl⟩⟩

end

end CollarCellsSanity

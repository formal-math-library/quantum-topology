import Canon.Lemmas.ComplementaryLemmas.MixedStratification.LineFunctors

/-!
# The Tate twists on the projective line

The Tate twists `ComplementaryLemmas.lineTwist` of the mixed perverse sheaves on the projective line are
the shifts of the grading. They commute with the restriction to the affine line and with the
extension from the point at infinity.
-/

noncomputable section

namespace ComplementaryLemmas

open CategoryTheory Limits ZeroObject

universe u

/-- The arrows to the closed vertices commute with equalities of degrees. -/
theorem toClosed_comp_eqToHom {m n : ℤ} (h : m = n) :
    toClosed m ≫ eqToHom (congrArg (Paths.of _).obj (congrArg LineVertex.closed h)) =
      eqToHom (congrArg (Paths.of _).obj (congrArg LineVertex.opened h)) ≫ toClosed n := by
  subst h
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The arrows to the open vertices commute with equalities of degrees. -/
theorem toOpened_comp_eqToHom {m m' n n' : ℤ} (h : m = m') (hn : n = m + 2) (hn' : n' = m' + 2)
    (h' : n = n') :
    toOpened m hn ≫ eqToHom (congrArg (Paths.of _).obj (congrArg LineVertex.opened h')) =
      eqToHom (congrArg (Paths.of _).obj (congrArg LineVertex.closed h)) ≫ toOpened m' hn' := by
  subst h h'
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The translation of the quiver by `n`. -/
def lineTranslate (n : ℤ) : Paths LineVertex ⥤ Paths LineVertex :=
  Paths.lift
    { obj := fun
        | .opened m => (Paths.of LineVertex).obj (.opened (m + n))
        | .closed m => (Paths.of LineVertex).obj (.closed (m + n))
      map := fun
        | .toClosed m => toClosed (m + n)
        | .toOpened m h => toOpened (m + n) (by omega) }

/-- The translation of the arrows to the closed vertices. -/
theorem lineTranslate_map_toClosed (n m : ℤ) :
    (lineTranslate n).map (toClosed m) = toClosed (m + n) := Paths.lift_toPath _ _

/-- The translation of the arrows to the open vertices. -/
theorem lineTranslate_map_toOpened (n m : ℤ) {m' : ℤ} (h : m' = m + 2) :
    (lineTranslate n).map (toOpened m h) =
      toOpened (m + n) (m := m' + n) (by omega) := Paths.lift_toPath _ _

/-- Translations are injective on the vertices. -/
theorem lineTranslate_obj_injective (n : ℤ) : Function.Injective (lineTranslate n).obj := fun
  | .opened _, .opened _, h =>
    congrArg LineVertex.opened (add_left_injective n (LineVertex.opened.inj h))
  | .closed _, .closed _, h =>
    congrArg LineVertex.closed (add_left_injective n (LineVertex.closed.inj h))

/-- The relation for an open vertex whose degree is given by an equation. -/
theorem lineRelation_toOpened (n : ℤ) {m : ℤ} (h : m = n + 2) :
    lineRelation (toClosed n ≫ toOpened n h) := by
  subst h
  exact MorphismProperty.ofHoms.mk n

/-- Translations preserve the relation. -/
theorem lineRelation_le (n : ℤ) : lineRelation ≤ lineRelation.inverseImage (lineTranslate n) := by
  rintro _ _ _ ⟨m⟩
  change lineRelation _
  rw [Functor.map_comp, lineTranslate_map_toClosed, lineTranslate_map_toOpened]
  exact lineRelation_toOpened _ _

/-- The translation by zero is the identity. -/
def lineTranslateZero : lineTranslate 0 ≅ 𝟭 (Paths LineVertex) :=
  Paths.liftNatIso (fun
    | .opened m => eqToIso (congrArg (Paths.of _).obj (congrArg LineVertex.opened (add_zero m)))
    | .closed m => eqToIso (congrArg (Paths.of _).obj (congrArg LineVertex.closed (add_zero m))))
    fun
    | .toClosed m => (lineTranslate_map_toClosed 0 m =≫ _).trans
        (toClosed_comp_eqToHom (add_zero m))
    | .toOpened m h => (lineTranslate_map_toOpened 0 m h =≫ _).trans
        (toOpened_comp_eqToHom (add_zero m) _ h (add_zero _))

/-- Translations compose as the integers add. -/
def lineTranslateAdd (m n : ℤ) : lineTranslate (m + n) ≅ lineTranslate n ⋙ lineTranslate m :=
  have h (i : ℤ) : i + (m + n) = i + n + m := by omega
  Paths.liftNatIso (fun
    | .opened i => eqToIso (congrArg (Paths.of _).obj (congrArg LineVertex.opened (h i)))
    | .closed i => eqToIso (congrArg (Paths.of _).obj (congrArg LineVertex.closed (h i))))
    fun
    | .toClosed i => (lineTranslate_map_toClosed _ i =≫ _).trans <|
        (toClosed_comp_eqToHom (h i)).trans <|
        _ ≫= ((congrArg (lineTranslate m).map (lineTranslate_map_toClosed n i)).trans
          (lineTranslate_map_toClosed m _)).symm
    | .toOpened i h' => (lineTranslate_map_toOpened _ i h' =≫ _).trans <|
        (toOpened_comp_eqToHom (h i) _ _ (h _)).trans <|
        _ ≫= ((congrArg (lineTranslate m).map (lineTranslate_map_toOpened n i h')).trans
          (lineTranslate_map_toOpened m _ _)).symm

variable (k : Type u) [Field k]

/-- The Tate twist `⟨n⟩`: the shift of the grading by `n`. -/
def lineTwist (n : ℤ) : LineReps k ⥤ LineReps k :=
  reindex k (lineTranslate n) (lineTranslate_obj_injective n) (lineRelation_le n)

instance (n : ℤ) : PreservesFiniteLimits (lineTwist k n) := by unfold lineTwist; infer_instance
instance (n : ℤ) : PreservesFiniteColimits (lineTwist k n) := by unfold lineTwist; infer_instance
instance (n : ℤ) : (lineTwist k n).Additive := by unfold lineTwist; infer_instance
instance (n : ℤ) : (lineTwist k n).Linear k := by unfold lineTwist; infer_instance

/-- The twist by zero is the identity. -/
def lineTwistZero : lineTwist k 0 ≅ 𝟭 (LineReps k) :=
  reindexIso k _ _ _ (G' := 𝟭 _) Function.injective_id le_rfl lineTranslateZero ≪≫
    reindexId k lineRelation Function.injective_id le_rfl

/-- The twists compose as the integers add. -/
def lineTwistAdd (m n : ℤ) : lineTwist k (m + n) ≅ lineTwist k m ⋙ lineTwist k n :=
  reindexIso k _ _ _ (G' := lineTranslate n ⋙ lineTranslate m)
    ((lineTranslate_obj_injective m).comp (lineTranslate_obj_injective n))
    (fun _ _ _ h => lineRelation_le m _ (lineRelation_le n _ h)) (lineTranslateAdd m n) ≪≫
    reindexComp k (lineTranslate m) (lineTranslate_obj_injective m) (lineRelation_le m)
      (lineTranslate n) (lineTranslate_obj_injective n) (lineRelation_le n) _ _

/-- The restriction to the affine line commutes with the twists. -/
def openPartTwist (n : ℤ) : lineTwist k n ⋙ openPart k ≅ openPart k ⋙ gradedTwist k n :=
  have h : Function.Injective (openedIndex ⋙ lineTranslate n).obj :=
    (lineTranslate_obj_injective n).comp openedIndex_injective
  (reindexComp k (lineTranslate n) (lineTranslate_obj_injective n) (lineRelation_le n) openedIndex
    openedIndex_injective bot_le h bot_le).symm ≪≫
  reindexIso k (openedIndex ⋙ lineTranslate n) h bot_le (G' := translate n ⋙ openedIndex)
    (openedIndex_injective.comp (translate_obj_injective n)) bot_le
    (Discrete.natIso fun _ => Iso.refl _) ≪≫
  reindexComp k openedIndex openedIndex_injective bot_le (translate n) (translate_obj_injective n)
    bot_le _ _

/-- The extension from the point at infinity commutes with the twists. -/
def extendClosedTwist (n : ℤ) :
    gradedTwist k n ⋙ extendClosed k ≅ extendClosed k ⋙ lineTwist k n :=
  have h (V) : IsZero ((0 : GradedSpaces k ⥤ ModuleCat.{u} k).obj V) := (isZero_zero _).obj V
  NatIso.ofComponents (fun V => (finiteReps k _).isoMk (Paths.liftNatIso (fun
    | .opened _ => (h ((gradedTwist k n).obj V)).iso (h V)
    | .closed m => Iso.refl ((degreePart k (m + n)).obj V)) fun
    | .toClosed _ => (h _).eq_of_src _ _
    | .toOpened _ _ => (h _).eq_of_tgt _ _))
    fun _ => lineHom_ext (fun _ => (h _).eq_of_src _ _) fun _ => rfl

end ComplementaryLemmas

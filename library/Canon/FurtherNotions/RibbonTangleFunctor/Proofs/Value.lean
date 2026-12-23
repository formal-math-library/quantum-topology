import Canon.Lemmas.ModifiedTrace.TwistedDuality
import Canon.Lemmas.RibbonTangleFunctor.Agreement
import Canon.Lemmas.RibbonTangleFunctor.ElementaryTangles
import Canon.FurtherNotions.RibbonTangleFunctor.Proofs.RibbonStructure
import Canon.FurtherNotions.RibbonTangleFunctor.Proofs.TangleCategory
import Canon.Published2.TangleCalculus

/-!
# The functor of Reshetikhin and Turaev

Ribbon tangles are read as expressions in elementary graphs, and the elementary tangles as the
elementary graphs. The value of the expressions in a strict ribbon category `V` is a strict monoidal
functor on the category of ribbon tangles. It is the only one with the prescribed values at the
elementary tangles.

## Main definitions

* `value r`: the functor.

## Main results

* `isValue_value`: the functor has the prescribed values.
* `IsValue.eq`: the values at the elementary tangles determine the functor.
-/

open CategoryTheory MonoidalCategory RibbonDiagramB TangleStacking

universe v u

noncomputable section

namespace ComparisonTheorems.RibbonTangleFunctor

attribute [local instance] braided rigid

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The value of a rebracketing in a strict monoidal category is an identity. -/
theorem exists_map_eq_eqToHom [TensorCat.IsStrictMonoidal V] {X Y : FreeMonoidalCategory (V × Bool)}
    (s : X ⟶ Y) : ∃ e, (FreeMonoidalCategory.project signedObj).map s = eqToHom e := by
  have inv : ∀ {a b : V} {i : a ≅ b} {e : a = b}, i.hom = eqToHom e → i.inv = eqToHom e.symm :=
    fun {_ _ i e} h => (Iso.inv_eq_inv i (eqToIso e)).2 h
  induction s using FreeMonoidalCategory.Hom.inductionOn with
  | id X => exact ⟨rfl, (FreeMonoidalCategory.project signedObj).map_id X⟩
  | α_hom X Y Z => exact ⟨_, TensorCat.IsStrictMonoidal.associator_eq _ _ _⟩
  | α_inv X Y Z => exact ⟨_, inv (TensorCat.IsStrictMonoidal.associator_eq _ _ _)⟩
  | l_hom X => exact ⟨_, TensorCat.IsStrictMonoidal.unitor_unit_tensor_eq _⟩
  | l_inv X => exact ⟨_, inv (TensorCat.IsStrictMonoidal.unitor_unit_tensor_eq _)⟩
  | ρ_hom X => exact ⟨_, TensorCat.IsStrictMonoidal.unitor_tensor_unit_eq _⟩
  | ρ_inv X => exact ⟨_, inv (TensorCat.IsStrictMonoidal.unitor_tensor_unit_eq _)⟩
  | comp f g hf hg =>
    obtain ⟨e, he⟩ := hf
    obtain ⟨e', he'⟩ := hg
    exact ⟨e.trans e', by rw [Functor.map_comp, he, he', eqToHom_trans]⟩
  | whiskerLeft X f hf =>
    obtain ⟨e, he⟩ := hf
    obtain ⟨f⟩ := f
    exact ⟨_, (congrArg (obj X ◁ ·) he).trans (whiskerLeft_eqToHom (obj X) e)⟩
  | whiskerRight f X hf =>
    obtain ⟨e, he⟩ := hf
    obtain ⟨f⟩ := f
    exact ⟨_, (congrArg (· ▷ obj X) he).trans (eqToHom_whiskerRight e (obj X))⟩

/-- A tangle that is read as an expression of the class `f` has the class `f`. -/
theorem arrow_classOf_eq {K : RibbonTangle V} {x y : TangObjCS V} {X Y : GraphCat V}
    {E : RibbonDiagramB V X Y} (hK : IsReadAs K E) {f : x ⟶ y} (hf : Reads f (GraphCat.homMk E)) :
    Arrow.mk (classOf K) = Arrow.mk f := by
  obtain ⟨K', E', hR, rfl, hE⟩ := id hf
  have hs := hK.source_eq.trans (hR.source_eq.symm.trans K'.2.1)
  have ht := hK.target_eq.trans (hR.target_eq.symm.trans K'.2.2)
  rw [arrow_classOf hs ht]
  exact congrArg Arrow.mk ((Reads.eq_iff ⟨⟨K, hs, ht⟩, E, hK, rfl, rfl⟩ hf).2 rfl)

/-- Two functors with the same value at a tangle agree at the class of the tangle. -/
theorem agree_of_classOf {C : Type*} [Category* C] {G F : TangObjCS V ⥤ C} {K : RibbonTangle V}
    {a : Arrow C} (hG : Arrow.mk (G.map (classOf K)) = a) (hF : Arrow.mk (F.map (classOf K)) = a)
    {x y : TangObjCS V} {X Y : GraphCat V} {E : RibbonDiagramB V X Y} (hK : IsReadAs K E)
    {f : x ⟶ y} (hf : Reads f (GraphCat.homMk E)) : Agree G F f := by
  have e := arrow_classOf_eq hK hf
  exact (congrArg G.mapArrow.obj e).symm.trans
    ((hG.trans hF.symm).trans (congrArg F.mapArrow.obj e))

/-! ### The functor -/

section Value

variable [BraidedCategory V] (r : TensorCat.RibbonStructure V)

/-- The functor of Reshetikhin and Turaev on the classes of ribbon tangles: the value of the
expressions as which a tangle is read. -/
def value : TangObjCS V ⥤ V :=
  tangleReading ⋙ r.tangleCalculus

/-- The functor preserves the tensor product. -/
theorem value_isStrict [TensorCat.IsStrictMonoidal V] :
    ∃ _ : (value r).Monoidal, Functor.Monoidal.IsStrict (value r) := by
  let _ : (value r).Monoidal := inferInstanceAs (tangleReading ⋙ r.tangleCalculus).Monoidal
  refine ⟨inferInstance, ⟨rfl, (Category.id_comp _).trans (r.tangleCalculus.map_id _)⟩,
    fun x y => ?_⟩
  obtain ⟨e, he⟩ := exists_map_eq_eqToHom (rowTensor x y)
  exact ⟨e, (Category.id_comp _).trans he⟩

/-- The functor sends a tangle that is read as the expression `E` to the value of `E`. -/
theorem arrow_value_map {K : RibbonTangle V} (x y : List (V × Bool))
    {E : RibbonDiagramB V (row x) (row y)} (hK : IsReadAs K E) :
    Arrow.mk ((value r).map (classOf K)) = Arrow.mk (eval r.twist E) := by
  have hs : K.source = x := hK.source_eq.trans (word_row x)
  have ht : K.target = y := hK.target_eq.trans (word_row y)
  refine (congrArg (value r).mapArrow.obj (arrow_classOf hs ht)).trans ?_
  exact congrArg (fun f => Arrow.mk (r.tangleCalculus.map f)) ((Reads.eq_iff (reads_map _)
    ⟨⟨K, hs, ht⟩, E, hK, rfl, rfl⟩).1 rfl)

end Value

/-! ### Uniqueness -/

section Unique

variable {C : Type*} [Category* C] [MonoidalCategory C] {G F : TangObjCS V ⥤ C}
  (hG : ∃ _ : G.Monoidal, Functor.Monoidal.IsStrict G)
  (hF : ∃ _ : F.Monoidal, Functor.Monoidal.IsStrict F)
  (hobj : ∀ x, G.obj x = F.obj x)
  (hη : ∀ (X : V) {f : ofWord V [] ⟶ ofWord V [(X, false), (X, true)]},
    Reads f (GraphCat.homMk (.cup X)) → Agree G F f)
  (hε : ∀ (X : V) {f : ofWord V [(X, true), (X, false)] ⟶ ofWord V []},
    Reads f (GraphCat.homMk (.cap X)) → Agree G F f)

include hG hF hobj hη hε

/-- Strict monoidal functors that agree at the objects, the cups, the caps and the braidings of
downward letters agree at all braidings. -/
theorem agree_braiding
    (hβ : ∀ X Y, Agree G F (β_ (ofWord V [(X, false)]) (ofWord V [(Y, false)])).hom)
    (x y : List (V × Bool)) : Agree G F (β_ (ofWord V x) (ofWord V y)).hom := by
  have left (X : V) (b : TangObjCS V) (hb : Agree G F (β_ (ofWord V [(X, false)]) b).hom) :
      Agree G F (β_ (ofWord V [(X, true)]) b).hom := by
    obtain ⟨P, hP, hP'⟩ := exists_pairing (ofWord V [(X, false)])
    let _ : ExactPairing (ofWord V [(X, false)]) (ofWord V [(X, true)]) := P
    exact Agree.braiding_dual_left hG hF hobj (hη X hP) (hε X hP') hb
  have right (X : V) (b : TangObjCS V) (hb : Agree G F (β_ b (ofWord V [(X, false)])).hom) :
      Agree G F (β_ b (ofWord V [(X, true)])).hom := by
    obtain ⟨P, hP, hP'⟩ := exists_pairing (ofWord V [(X, false)])
    let _ : ExactPairing (ofWord V [(X, false)]) (ofWord V [(X, true)]) := P
    exact Agree.braiding_dual_right hG hF hobj (hη X hP) (hε X hP') hb
  have letter : ∀ a b : V × Bool, Agree G F (β_ (ofWord V [a]) (ofWord V [b])).hom := by
    rintro ⟨X, _ | _⟩ ⟨Y, _ | _⟩
    exacts [hβ X Y, right Y _ (hβ X Y), left X _ (hβ X Y), right Y _ (left X _ (hβ X Y))]
  have word (a : V × Bool) : Agree G F (β_ (ofWord V [a]) (ofWord V y)).hom := by
    induction y with
    | nil => exact (Agree.braiding_unit hobj _).1
    | cons b y ih => exact Agree.braiding_tensor_right hG hF hobj (letter a b) ih
  induction x with
  | nil => exact (Agree.braiding_unit hobj _).2
  | cons a x ih => exact Agree.braiding_tensor_left hG hF hobj (word a) ih

variable (hβ : ∀ x y, Agree G F (β_ (ofWord V x) (ofWord V y)).hom)

include hβ

/-- Strict monoidal functors that agree at the objects, the cups, the caps, the braidings and the
twists of downward letters agree at all twists. -/
theorem agree_twist (hφ : ∀ X, Agree G F (fullTwist.hom.app (ofWord V [(X, false)])))
    (x : List (V × Bool)) : Agree G F (fullTwist.hom.app (ofWord V x)) := by
  have letter : ∀ a : V × Bool, Agree G F (fullTwist.hom.app (ofWord V [a])) := by
    rintro ⟨X, _ | _⟩
    · exact hφ X
    · have hm : _ = fullTwist.hom.app (ofWord V [(X, true)]) :=
        isRibbon_fullTwist.2 (ofWord V [(X, false)])
      obtain ⟨hP, hP'⟩ := (exists_pairing (ofWord V [(X, false)])).choose_spec
      rw [← hm]
      exact (Agree.inv (Agree.rightUnitor hobj _)).comp
        ((Agree.whiskerLeft hG hF hobj (hη X hP) _).comp
          ((Agree.whiskerLeft hG hF hobj (Agree.whiskerRight hG hF hobj (hφ X) _) _).comp
            ((Agree.inv (Agree.associator hobj _ _ _)).comp
              ((Agree.whiskerRight hG hF hobj (hε X hP') _).comp (Agree.leftUnitor hobj _)))))
  induction x with
  | nil =>
    have h₀ : fullTwist.hom.app (ofWord V []) = 𝟙 (ofWord V []) :=
      ModifiedTrace.twist_app_tensorUnit isRibbon_fullTwist.1
    rw [h₀]
    exact Agree.id (hobj _)
  | cons a x ih =>
    have h₀ := isRibbon_fullTwist.1 (ofWord V [a]) (ofWord V x)
    refine (congrArg (Agree G F) h₀).mpr ?_
    exact (hβ [a] x).comp ((hβ x [a]).comp ((letter a).tensor hG hF ih))

/-- Strict monoidal functors that agree at the objects, the cups, the caps, the braidings and the
twists agree at every class of tangles. -/
theorem agree_of_reads (hφ : ∀ x, Agree G F (fullTwist.hom.app x))
    {X Y : FreeMonoidalCategory (V × Bool)} {E : RibbonDiagramB V X Y} (hE : E.IsTangle)
    {x y : TangObjCS V} (hx : word X = x) (hy : word Y = y) {f : x ⟶ y}
    (hf : Reads f (GraphCat.homMk E)) : Agree G F f := by
  subst hx hy
  induction E with
  | id X =>
    rw [(Reads.eq_iff hf (reads_id rfl)).2 rfl]
    exact Agree.id (hobj _)
  | comp E E' ih ih' =>
    obtain ⟨g, hg⟩ := exists_reads rfl rfl hE.1
    obtain ⟨g', hg'⟩ := exists_reads rfl rfl hE.2
    rw [(Reads.eq_iff hf (hg.comp hg')).2 rfl]
    exact (ih hE.1 hg).comp (ih' hE.2 hg')
  | tensor E E' ih ih' =>
    obtain ⟨g, hg⟩ := exists_reads rfl rfl hE.1
    obtain ⟨g', hg'⟩ := exists_reads rfl rfl hE.2
    rw [(Reads.eq_iff hf (hg.tensor hg')).2 rfl]
    exact (ih hE.1 hg).tensor hG hF (ih' hE.2 hg')
  | struct s =>
    rw [(Reads.eq_iff hf (reads_rebracket s rfl (isReadAs_verticalOn s).target_eq)).2 rfl]
    exact Agree.eqToHom (hobj _) _
  | crossing X Y =>
    rw [(Reads.eq_iff hf (reads_braiding rfl rfl)).2 rfl]
    exact hβ _ _
  | crossingInv X Y =>
    rw [((BraidedCategory.braiding (C := TangObjCS V) (word X) (word Y)).comp_hom_eq_id (f := f)).1
      ((Reads.eq_iff (hf.comp (reads_braiding rfl rfl)) (reads_id rfl)).2
        (GraphCat.Hom.sound (.crossingInv_crossing X Y)))]
    exact (hβ _ _).inv
  | twist X =>
    rw [(Reads.eq_iff hf (reads_fullTwist rfl)).2 rfl]
    exact hφ _
  | twistInv X =>
    rw [((fullTwist.app (word X)).comp_hom_eq_id (f := f)).1
      ((Reads.eq_iff (hf.comp (reads_fullTwist rfl)) (reads_id rfl)).2
        (GraphCat.Hom.sound (.twistInv_twist X)))]
    exact Agree.inv (f := fullTwist.app (word X)) (hφ _)
  | cup X => exact hη X hf
  | cap X => exact hε X hf
  | coupon => exact hE.elim

end Unique

section Main

variable [BraidedCategory V] {θ : 𝟭 V ≅ 𝟭 V}

/-- The conditions on the functor of Reshetikhin and Turaev: it preserves the tensor product and has
the prescribed values at the letters and at the elementary tangles with downward ribbons. -/
def IsValue (θ : 𝟭 V ≅ 𝟭 V) (G : TangObjCS V ⥤ V) : Prop :=
  (∃ _ : G.Monoidal, Functor.Monoidal.IsStrict G) ∧
  (∀ X, G.obj (ofWord V [(X, false)]) = X ∧ G.obj (ofWord V [(X, true)]) = Xᘁ) ∧
  (∀ K X Y, IsCrossing K true (X, false) (Y, false) →
    Arrow.mk (G.map (classOf K)) = Arrow.mk (β_ X Y).hom) ∧
  (∀ K X, IsFullTwist K (X, false) → Arrow.mk (G.map (classOf K)) = Arrow.mk (θ.hom.app X)) ∧
  (∀ K X, IsCup K (X, false) → Arrow.mk (G.map (classOf K)) = Arrow.mk (η_ X Xᘁ)) ∧
  ∀ K X, IsCap K (X, false) → Arrow.mk (G.map (classOf K)) = Arrow.mk (ε_ X Xᘁ)

/-- The conditions determine the functor. -/
theorem IsValue.eq {G F : TangObjCS V ⥤ V} (hG : IsValue θ G)
    (hF : IsValue θ F) : G = F := by
  obtain ⟨hG, hG₁, hG₂, hG₃, hG₄, hG₅⟩ := hG
  obtain ⟨hF, hF₁, hF₂, hF₃, hF₄, hF₅⟩ := hF
  have hobj : ∀ x, G.obj x = F.obj x := by
    obtain ⟨_, ⟨e, -⟩, hμ⟩ := hG
    obtain ⟨_, ⟨e', -⟩, hμ'⟩ := hF
    intro (x : List (V × Bool))
    induction x with
    | nil => exact e.symm.trans e'
    | cons a x ih =>
      obtain ⟨m, -⟩ := hμ (ofWord V [a]) (ofWord V x)
      obtain ⟨m', -⟩ := hμ' (ofWord V [a]) (ofWord V x)
      have ha : G.obj (ofWord V [a]) = F.obj (ofWord V [a]) := by
        obtain ⟨X, _ | _⟩ := a
        exacts [(hG₁ X).1.trans (hF₁ X).1.symm, (hG₁ X).2.trans (hF₁ X).2.symm]
      exact m.symm.trans ((congrArg₂ (· ⊗ ·) ha ih).trans m')
  have hη (X : V) {f : ofWord V [] ⟶ ofWord V [(X, false), (X, true)]}
      (hf : Reads f (GraphCat.homMk (.cup X))) : Agree G F f :=
    (exists_isCup (X, false)).elim fun K hK =>
      agree_of_classOf (hG₄ K X hK) (hF₄ K X hK) hK.isReadAs hf
  have hε (X : V) {f : ofWord V [(X, true), (X, false)] ⟶ ofWord V []}
      (hf : Reads f (GraphCat.homMk (.cap X))) : Agree G F f :=
    (exists_isCap (X, false)).elim fun K hK =>
      agree_of_classOf (hG₅ K X hK) (hF₅ K X hK) hK.isReadAs hf
  have hβ := agree_braiding hG hF hobj hη hε fun X Y =>
    (exists_isCrossing true (X, false) (Y, false)).elim fun K hK =>
      agree_of_classOf (hG₂ K X Y hK) (hF₂ K X Y hK) hK.isReadAs (reads_braiding rfl rfl)
  have hφ := agree_twist hG hF hobj hη hε hβ fun X => (exists_isFullTwist (X, false)).elim
    fun K hK => agree_of_classOf (hG₃ K X hK) (hF₃ K X hK) hK.isReadAs (reads_fullTwist rfl)
  refine Arrow.functor_ext fun x y f => ?_
  obtain ⟨K, rfl⟩ := TangHomCS.exists_mk f
  obtain ⟨E, hE, hK⟩ := exists_isReadAs (X := row x) (Y := row y) (K.2.1.trans (word_row x).symm)
    (K.2.2.trans (word_row y).symm)
  exact agree_of_reads hG hF hobj hη hε hβ hφ hE (word_row x) (word_row y) ⟨K, E, hK, rfl, rfl⟩

variable [TensorCat.IsStrictMonoidal V]

/-- The value of the expressions satisfies the conditions. -/
theorem isValue_value (r : TensorCat.RibbonStructure V) : IsValue r.twist (value r) := by
  refine ⟨value_isStrict r, fun X => ⟨rfl, rfl⟩, fun K X Y hK => ?_, fun K X hK => ?_,
    fun K X hK => ?_, fun K X hK => ?_⟩
  · exact arrow_value_map r [(X, false), (Y, false)] [(Y, false), (X, false)] hK.isReadAs
  · exact arrow_value_map r [(X, false)] [(X, false)] hK.isReadAs
  · exact arrow_value_map r [] [(X, false), (X, true)] hK.isReadAs
  · exact arrow_value_map r [(X, true), (X, false)] [] hK.isReadAs

end Main

end ComparisonTheorems.RibbonTangleFunctor

end

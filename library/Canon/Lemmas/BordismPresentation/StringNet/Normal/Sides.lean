import Canon.Lemmas.BordismPresentation.StringNet.Normal.BlockLift
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Mate
import Canon.Lemmas.StringNet.Space

/-!
# The colouring of the dual graph given by lines on the sides of the edges

For every edge let a line of legs be given on each of its two sides and a value joining the two,
and for every face a value on the lines along its sides.  The strand across an edge gets the
product of the line on its positive side, the face on the negative side absorbs the value of the
edge.  A morphism on the line of a side moves to the value of the edge as its mate, in every
function of dual graphs that lets morphisms slide along the edges.

## Main definitions and results

* `BordismPresentation.StringNets.sideWord`, `sideMap`, `sidesValue`, `sidesClass`.
* `BordismPresentation.StringNets.SlidesAlong`: morphisms slide along the edges.
* `BordismPresentation.StringNets.sidesValue_step`: morphisms on the sides move to the edges.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous
open _root_.BordismPresentation.StringNet (lineObj opposite oppositeLine castLine)

universe w v u t

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}

/-- The opposite of a line as the dual of its product. -/
def toDual (T : List (C × Bool)) : lineObj (oppositeLine T) ⟶ (lineObj T)ᘁ :=
  (bundleDual T).inv ≫ (ρ_ ((lineObj T)ᘁ : C)).hom

/-- The mate of a morphism of lines is the dual of the morphism on the products. -/
theorem mate_comp_toDual {T T' : List (C × Bool)} (G : lineObj T' ⟶ lineObj T) :
    linePairing.mate G ≫ toDual T' = toDual T ≫ Gᘁ := by
  have hb : ((ρ_ (lineObj T')).hom ≫ G ≫ (ρ_ (lineObj T)).inv) ≫ (bundle T).hom =
      (bundle T').hom ≫ G := by
    simp [bundle]
    rfl
  have h : (bundleDual T).inv ≫ linePairing.mate (A := [(lineObj T', true)])
      (B := [(lineObj T, true)]) ((ρ_ (lineObj T')).hom ≫ G ≫ (ρ_ (lineObj T)).inv) =
      linePairing.mate G ≫ (bundleDual T').inv :=
    ((linePairing.mate_comp (A := [(lineObj T', true)]) (B := [(lineObj T, true)]) (D := T)
      _ (bundle T).hom).symm.trans (congrArg linePairing.mate hb)).trans (linePairing.mate_comp
        (A := [(lineObj T', true)]) (B := T') (D := T) (bundle T').hom G)
  have h' : ((ρ_ ((lineObj T)ᘁ : C)).hom ≫ Gᘁ ≫ (ρ_ ((lineObj T')ᘁ : C)).inv) ≫
      (ρ_ ((lineObj T')ᘁ : C)).hom = (ρ_ ((lineObj T)ᘁ : C)).hom ≫ Gᘁ := by
    simp
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (ρ_ ((lineObj T')ᘁ : C)).hom)
    (h.symm.trans (congrArg ((bundleDual T).inv ≫ ·) (mate_out G)))).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg ((bundleDual T).inv ≫ ·) h').trans
    (Category.assoc _ _ _).symm)

/-- A morphism on the legs that are not bent follows the bent value. -/
theorem bend_comp_top {B T T' : List (C × Bool)} (c : 𝟙_ C ⟶ lineObj (oppositeLine B ++ T))
    (f : lineObj T ⟶ lineObj T') (h : oppositeLine B ++ T = oppositeLine B ++ (T ++ []))
    (h' : oppositeLine B ++ T' = oppositeLine B ++ (T' ++ [])) :
    linePairing.bend B rfl (c ≫ inWord (o := lineLetter) (oppositeLine B) [] h h' f) =
      linePairing.bend B rfl c ≫ f := by
  refine (linePairing.bend_comp (V := T) (V' := T') (A := oppositeLine B) (U := []) (W := [])
    (Y := T) (Y' := T') rfl rfl (by simp [revFlip]) h h' (by simp) (by simp) c f).trans ?_
  rw [inWord_whole]
  simp

/-- A value of an edge with morphisms on its two lines, bent. -/
theorem bend_sides {B B' T T' : List (C × Bool)} (H : lineObj B' ⟶ lineObj B)
    (G : lineObj T' ⟶ lineObj T) (c : 𝟙_ C ⟶ lineObj (oppositeLine B ++ oppositeLine T))
    (c' : 𝟙_ C ⟶ lineObj (oppositeLine B' ++ oppositeLine T'))
    (hc : c' = (c ≫ inWord (o := lineLetter) [] (oppositeLine T) (by simp [revFlip]) rfl
      (linePairing.mate H)) ≫ inWord (o := lineLetter) (oppositeLine B') []
        (by simp [revFlip]) (by simp [revFlip]) (linePairing.mate G)) :
    linePairing.bend B' rfl c' = H ≫ linePairing.bend B rfl c ≫ linePairing.mate G := by
  subst hc
  refine (bend_comp_top _ _ _ _).trans ?_
  refine (congrArg (· ≫ linePairing.mate G) (linePairing.bend_mate H rfl _ rfl rfl c)).trans ?_
  exact Category.assoc _ _ _

variable (o : _root_.StringNet.Orientation M)

/-- The line along a dart seen from the face on its left. -/
abbrev sideWord (T B : E → List (C × Bool)) (d : D) : List (C × Bool) :=
  if o.1 d then T (M.edge d) else B (M.edge d)

/-- The line along a side as the colour of the strand that crosses it: the product on a positive
side, the value of the edge followed by the dual of the product on a negative one. -/
def sideMap (T B : E → List (C × Bool))
    (c : ∀ e, 𝟙_ C ⟶ lineObj (oppositeLine (B e) ++ oppositeLine (T e))) (d : D) :
    lineObj (sideWord o T B d) ⟶ _root_.StringNet.leg M o (fun e => lineObj (T e)) d :=
  if h : o.1 d then eqToHom (by simp [sideWord, _root_.StringNet.leg, h, _root_.StringNet.signed])
  else castLine (if_neg h) ≫ linePairing.bend (B (M.edge d)) rfl (c (M.edge d)) ≫
    toDual (T (M.edge d)) ≫ eqToHom (by simp [_root_.StringNet.leg, h, _root_.StringNet.signed])

/-- A function of the graphs with one strand across every edge and one vertex with the source `U f`
in every face lets morphisms slide along the strands. -/
def SlidesAlong {N : Type*} (base : F → D) {U : F → C}
    (cls : ∀ X : E → C, (∀ f, U f ⟶ _root_.StringNet.boundaryWord M o base X f) → N) : Prop :=
  ∀ ⦃X Y : E → C⦄ (g : ∀ e, X e ⟶ Y e) (ψ : ∀ f, U f ⟶
    listObj (fun d => _root_.StringNet.mixed (o.1 d) (X (M.edge d)) (Y (M.edge d)))
      (_root_.StringNet.walk M (base f))),
    cls X (fun f => ψ f ≫ listMap (fun d => _root_.StringNet.toSource (o.1 d) (g (M.edge d))) _) =
      cls Y (fun f => ψ f ≫ listMap (fun d => _root_.StringNet.toTarget (o.1 d) (g (M.edge d))) _)

/-- The value of a function of dual graphs on the colouring given by lines on the sides. -/
noncomputable def sidesValue {N : Type*} {base : F → D} {U : F → C}
    (cls : ∀ X : E → C, (∀ f, U f ⟶ _root_.StringNet.boundaryWord M o base X f) → N)
    (T B : E → List (C × Bool))
    (c : ∀ e, 𝟙_ C ⟶ lineObj (oppositeLine (B e) ++ oppositeLine (T e)))
    (φ : ∀ f, U f ⟶ lineObj ((_root_.StringNet.walk M (base f)).flatMap (sideWord o T B))) : N :=
  cls (fun e => lineObj (T e)) fun f => φ f ≫ blockMap (sideWord o T B) (sideMap o T B c) _

/-- Morphisms on the lines of the sides: `G` on the positive and `H` on the negative ones. -/
def sideStep {T T' B B' : E → List (C × Bool)} (G : ∀ e, lineObj (T' e) ⟶ lineObj (T e))
    (H : ∀ e, lineObj (B' e) ⟶ lineObj (B e)) (d : D) :
    lineObj (sideWord o T' B' d) ⟶ lineObj (sideWord o T B d) :=
  if h : o.1 d then castLine (if_pos h) ≫ G (M.edge d) ≫ castLine (if_pos h).symm
  else castLine (if_neg h) ≫ H (M.edge d) ≫ castLine (if_neg h).symm

variable {o}

omit [PivotalCategoryB C] in
/-- The two actions of a morphism on a strand along its direction. -/
theorem signedAct_true {b : Bool} (h : b = true) {X Y : C} (g : X ⟶ Y) :
    _root_.StringNet.toSource b g = eqToHom (by subst h; rfl) ∧
      _root_.StringNet.toTarget b g =
        eqToHom (by subst h; rfl) ≫ g ≫ eqToHom (by subst h; rfl) := by
  subst h
  exact ⟨rfl, ((Category.id_comp _).trans (Category.comp_id g)).symm⟩

omit [PivotalCategoryB C] in
/-- The two actions of a morphism on a strand against its direction. -/
theorem signedAct_false {b : Bool} (h : b = false) {X Y : C} (g : X ⟶ Y) :
    _root_.StringNet.toSource b g = eqToHom (by subst h; rfl) ≫ gᘁ ≫ eqToHom (by subst h; rfl) ∧
      _root_.StringNet.toTarget b g = eqToHom (by subst h; rfl) := by
  subst h
  exact ⟨((Category.id_comp _).trans (Category.comp_id (gᘁ))).symm, rfl⟩

/-- **Morphisms on the lines of the sides move to the values of the edges** as their mates. -/
theorem sidesValue_step {N : Type*} {base : F → D} {U : F → C}
    {cls : ∀ X : E → C, (∀ f, U f ⟶ _root_.StringNet.boundaryWord M o base X f) → N}
    (hcls : SlidesAlong o base cls) {T T' B B' : E → List (C × Bool)}
    (G : ∀ e, lineObj (T' e) ⟶ lineObj (T e)) (H : ∀ e, lineObj (B' e) ⟶ lineObj (B e))
    (c : ∀ e, 𝟙_ C ⟶ lineObj (oppositeLine (B e) ++ oppositeLine (T e)))
    (c' : ∀ e, 𝟙_ C ⟶ lineObj (oppositeLine (B' e) ++ oppositeLine (T' e)))
    (hc : ∀ e, c' e = (c e ≫ inWord (o := lineLetter) [] (oppositeLine (T e)) (by simp [revFlip])
      rfl (linePairing.mate (H e))) ≫ inWord (o := lineLetter) (oppositeLine (B' e)) []
        (by simp [revFlip]) (by simp [revFlip]) (linePairing.mate (G e)))
    (φ : ∀ f, U f ⟶ lineObj ((_root_.StringNet.walk M (base f)).flatMap (sideWord o T' B'))) :
    sidesValue o cls T B c (fun f => φ f ≫ blockLift (sideStep o G H) _) =
      sidesValue o cls T' B' c' φ := by
  let Z : D → C := fun d =>
    _root_.StringNet.mixed (o.1 d) (lineObj (T' (M.edge d))) (lineObj (T (M.edge d)))
  let m : ∀ d, lineObj (sideWord o T' B' d) ⟶ Z d := fun d =>
    if h : o.1 d then eqToHom (by simp [Z, sideWord, h, _root_.StringNet.mixed])
    else castLine (if_neg h) ≫ H (M.edge d) ≫ linePairing.bend (B (M.edge d)) rfl (c (M.edge d)) ≫
      toDual (T (M.edge d)) ≫ eqToHom (by simp [Z, h, _root_.StringNet.mixed])
  have hsrc : ∀ d, listMap (fun x => 𝟙 (lineLetter x)) (sideWord o T' B' d) ≫
      sideMap o T' B' c' d = m d ≫ _root_.StringNet.toSource (o.1 d) (G (M.edge d)) := by
    intro d
    erw [listMap_id, Category.id_comp]
    by_cases h : o.1 d
    · simp only [sideMap, m, dif_pos h]
      rw [(signedAct_true h (G (M.edge d))).1]
      exact (eqToHom_trans _ _).symm
    · simp only [sideMap, m, dif_neg h]
      rw [(signedAct_false (by simpa using h) (G (M.edge d))).1, bend_sides _ _ _ _ (hc _)]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      erw [Category.assoc, Category.assoc]
      refine congrArg (fun z => castLine _ ≫ H (M.edge d) ≫
        linePairing.bend (B (M.edge d)) rfl (c (M.edge d)) ≫ z) ?_
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ eqToHom _)
        (mate_comp_toDual (G (M.edge d)))).trans (Category.assoc _ _ _))
  have htgt : ∀ d, listMap (fun x => 𝟙 (lineLetter x)) (sideWord o T' B' d) ≫
      (sideStep o G H d ≫ sideMap o T B c d) =
      m d ≫ _root_.StringNet.toTarget (o.1 d) (G (M.edge d)) := by
    intro d
    erw [listMap_id, Category.id_comp]
    by_cases h : o.1 d
    · simp only [sideStep, sideMap, m, dif_pos h]
      rw [(signedAct_true h (G (M.edge d))).2]
      simp [castLine]
    · simp only [sideStep, sideMap, m, dif_neg h]
      rw [(signedAct_false (by simpa using h) (G (M.edge d))).2]
      simp [castLine]
  have := hcls (X := fun e => lineObj (T' e)) (Y := fun e => lineObj (T e)) G
    fun f => φ f ≫ blockMap (sideWord o T' B') m (_root_.StringNet.walk M (base f))
  refine Eq.trans ?_ (this.symm.trans ?_)
  · rw [sidesValue]
    congr 1
    funext f
    rw [Category.assoc, blockLift_comp_blockMap]
    have h := blockMap_naturality (sideWord o T' B') m _ _ _ htgt
      (_root_.StringNet.walk M (base f))
    rw [listMap_id, Category.id_comp] at h
    rw [Category.assoc]
    exact congrArg (φ f ≫ ·) h
  · congr 1
    funext f
    have h := blockMap_naturality (sideWord o T' B') m _ _ _ hsrc
      (_root_.StringNet.walk M (base f))
    rw [listMap_id, Category.id_comp] at h
    rw [Category.assoc]
    exact congrArg (φ f ≫ ·) h.symm

/-- A choice of a positive dart of every edge. -/
theorem positive_edge {pos : E → D} (hpos : ∀ e, M.edge (pos e) = e ∧ o.1 (pos e) = true) {d : D}
    (hd : o.1 d = true) : pos (M.edge d) = d := by
  rcases (M.edge_eq_iff d (pos (M.edge d))).1 (hpos _).1.symm with e | e
  · exact e
  · have := (hpos (M.edge d)).2
    rw [e, o.2, hd] at this
    cases this

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- Lines given dart by dart. -/
theorem sideWord_positive {pos : E → D} (hpos : ∀ e, M.edge (pos e) = e ∧ o.1 (pos e) = true)
    (W : D → List (C × Bool)) :
    sideWord o (fun e => W (pos e)) (fun e => W (M.flip (pos e))) = W := funext fun d => by
  cases hd : o.1 d
  · have := positive_edge hpos (d := M.flip d) (by rw [o.2, hd]; rfl)
    rw [show M.edge (M.flip d) = M.edge d from ((M.edge_eq_iff _ _).2 (.inr rfl)).symm] at this
    simp [sideWord, hd, this, M.flip_flip]
  · simp [sideWord, hd, positive_edge hpos hd]

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] (o) (base : F → D)

/-- The class of the colouring given by lines on the sides of the edges. -/
noncomputable def sidesClass (T B : E → List (C × Bool))
    (c : ∀ e, 𝟙_ C ⟶ lineObj (oppositeLine (B e) ++ oppositeLine (T e)))
    (φ : ∀ f, 𝟙_ C ⟶ lineObj ((_root_.StringNet.walk M (base f)).flatMap (sideWord o T B))) :
    _root_.StringNet.space k C M o base :=
  _root_.StringNet.mk k M o base (fun e => lineObj (T e))
    fun f => φ f ≫ blockMap (sideWord o T B) (sideMap o T B c) _

end BordismPresentation.StringNets

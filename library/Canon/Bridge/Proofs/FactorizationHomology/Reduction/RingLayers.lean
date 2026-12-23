/-
The cocycle law of the identification on an overlap, from the law of the shift in two layers.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.DeterminesNatural
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.LayerModels
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.RingOverlap

/-!
# Two layers on an overlap

An object `four` is paired from the base beside an outer ring and the marked object beside an
inner one.  If shifting the two rings in turn is shifting their product, through the comparisons
of the two ways of gluing them, then the identification on the overlap satisfies the cocycle law.

* `DiskFunctor.RingLayers`: the morphisms; `RingLayers.threeLayers`.
* `RingOverlap.glueAt_theta_app`: the identification pulled back, at given picks.
* `RingLayers.inTurn`, `outTurn`: the comparisons; `RingLayers.LawAt`: the law of the shift.
* `RingLayers.isLayerCocycle`, `isLayerCocycle_of_legs`: the cocycle law, from the law at all rings
  or at the legs of a cocone that determines the functors involved.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor

universe w vC uC uE

open Elements

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{w, w + 1} hC P}

namespace Elements

instance isIso_fac {W Y Z : F.Elements} (m : W ⟶ Y) [IsIso (Hom.fibre m)] (n : W ⟶ Z)
    [IsIso (Hom.fibre n)] (g : Y.base.1 ⟶ Z.base.1) (h : Hom.base m ≫ g = Hom.base n) :
    IsIso (Hom.fibre (fac m n g h)) :=
  IsIso.comp_isIso' (Functor.map_isIso (F.app g) (inv (Hom.fibre m))) (IsIso.comp_isIso'
    ((F.mapComp (Hom.base m) g _ h).app W.fibre).isIso_inv inferInstance)

theorem carry_comp {D X Y : {D : C // P D}} (c : D.1 ⟶ X.1) (k : X.1 ⟶ Y.1) (a : D.1 ⟶ Y.1)
    (ha : c ≫ k = a) (x : F.obj D) :
    carry a x ≫ lift ((F.mapComp c k a ha).hom.app x) = carry c x ≫ carry k _ := by
  refine (comp_lift _ _).trans (Eq.trans ?_ (Hom.comp_eq _ _ ha).symm)
  refine congrArg (Hom.mk (X := ⟨D, x⟩) (Y := ⟨Y, _⟩) a) ((Category.id_comp _).trans ?_)
  change _ = _ ≫ (F.app k).map (𝟙 _) ≫ 𝟙 _
  simp

/-- A map of values along a morphism, compared with the comparison of other picks. -/
theorem map_path_baseCompare {D Z X : {D : C // P D}} (o : F.obj D) {a a' : D.1 ⟶ Z.1}
    (γ : Path a a') (r : Z.1 ⟶ X.1) {p q : F.obj X}
    (n : (⟨D, o⟩ : F.Elements) ⟶ ⟨X, p⟩) (n' : (⟨D, o⟩ : F.Elements) ⟶ ⟨X, q⟩)
    [IsIso (Hom.fibre n)] [IsIso (Hom.fibre n')] (h : Hom.base n = a ≫ r)
    (h' : Hom.base n' = a' ≫ r)
    (δ : Path (Hom.base (Y := ⟨X, p⟩) n) (Hom.base (Y := ⟨X, q⟩) n'))
    (hδ : ∀ t, δ t = γ t ≫ r) :
    (F.app r).map (((F.map D Z).map (X := ⟨a⟩) (Y := ⟨a'⟩)
        (Path.Homotopic.Quotient.mk γ)).app o) ≫
        (baseCompare (carry a' o ≫ carry r _) n' h').hom =
      (baseCompare (carry a o ≫ carry r _) n h).hom ≫ (pathCompare n n' δ).hom := by
  have e : (F.app r).map (((F.map D Z).map (X := ⟨a⟩) (Y := ⟨a'⟩)
      (Path.Homotopic.Quotient.mk γ)).app o) =
        (pathCompare (carry a o ≫ carry r _) (carry a' o ≫ carry r _)
          (pathPostcomp hC γ r rfl rfl)).hom := by
    refine (pathCompare_eq _ ?_).symm
    refine ((congrArg (fun t => t ≫ lift _) (move_comp (carry a o) (carry r _) γ).symm).trans
      (Category.assoc _ _ _)).trans ?_
    refine (congrArg (move (carry a o) γ ≫ ·) (carry_natural r _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ carry r _) ?_))
    have hx := move_comp_lift_pathCompare (n := carry a o) (n' := carry a' o) γ
    simp [pathCompare] at hx
    exact hx
  rw [e, pathCompare_trans, pathCompare_trans]
  exact congrArg Iso.hom (pathCompare_homotopic
    (homotopic_const _ _ h h' fun t => (pathPostcomp_apply hC _ _ _ _ t).trans (hδ t).symm))
where
  homotopic_const {X : Type vC} [TopologicalSpace X] {x y x' y' : X} (p : Path x y)
      (q : Path x' y') (hx : x' = x) (hy : y' = y) (ht : ∀ t, p t = q t) :
      (p.trans ((Path.refl y).cast rfl hy)).Homotopic (((Path.refl x).cast rfl hx).trans q) := by
    subst hx hy
    obtain rfl : p = q := Path.ext (funext ht)
    exact ⟨(Path.Homotopy.transRefl p).trans (Path.Homotopy.reflTrans p).symm⟩

end Elements

namespace RingOverlap

variable (G : RingOverlap F) {T : Type uE} [Category.{w} T]
  (B : F.obj G.left₀ ⥤ F.obj G.right₀ ⥤ T)

/-- The value at a morphism to the model, compared with given picks. -/
def picksIso {D : {D : C // P D}} (a : D.1 ⟶ G.both.1) (o : F.obj D) {p : F.obj G.left₀}
    {q : F.obj G.right₀} (n : (⟨D, o⟩ : F.Elements) ⟶ ⟨G.left₀, p⟩)
    (n' : (⟨D, o⟩ : F.Elements) ⟶ ⟨G.right₀, q⟩) [IsIso (Hom.fibre n)] [IsIso (Hom.fibre n')]
    (h : Hom.base n = a ≫ G.fst) (h' : Hom.base n' = a ≫ G.snd) :
    (G.bothValue B).obj ((F.app a).obj o) ≅ (B.obj p).obj q :=
  (Functor.uncurry.obj B).mapIso
    (Iso.prod (baseCompare (carry a o ≫ carry G.fst _) n h)
      (baseCompare (carry a o ≫ carry G.snd _) n' h') :
      ((F.app G.fst).prod' (F.app G.snd)).obj ((F.app a).obj o) ≅ (p, q))

theorem picksIso_comp {D : {D : C // P D}} (c : D.1 ⟶ G.three.1) (k : G.three.1 ⟶ G.both.1)
    (a : D.1 ⟶ G.both.1) (ha : c ≫ k = a) (o : F.obj D) {p : F.obj G.left₀} {q : F.obj G.right₀}
    {m : (⟨G.three, (F.app c).obj o⟩ : F.Elements) ⟶ ⟨G.left₀, p⟩}
    {m' : (⟨G.three, (F.app c).obj o⟩ : F.Elements) ⟶ ⟨G.right₀, q⟩}
    {n : (⟨D, o⟩ : F.Elements) ⟶ ⟨G.left₀, p⟩} {n' : (⟨D, o⟩ : F.Elements) ⟶ ⟨G.right₀, q⟩}
    [IsIso (Hom.fibre m)] [IsIso (Hom.fibre m')] [IsIso (Hom.fibre n)] [IsIso (Hom.fibre n')]
    (hm : Hom.base m = k ≫ G.fst) (hm' : Hom.base m' = k ≫ G.snd) (hn : Hom.base n = a ≫ G.fst)
    (hn' : Hom.base n' = a ≫ G.snd) (e : carry c o ≫ m = n) (e' : carry c o ≫ m' = n') :
    (G.bothValue B).map ((F.mapComp c k a ha).hom.app o) ≫
        (G.picksIso B k _ m m' hm hm').hom =
      (G.picksIso B a o n n' hn hn').hom := by
  refine (Functor.map_comp _ _ _).symm.trans (congrArg (Functor.uncurry.obj B).map ?_)
  have key : ∀ {X : {D : C // P D}} (r : G.both.1 ⟶ X.1),
      (carry a o ≫ carry r _) ≫ lift ((F.app r).map ((F.mapComp c k a ha).hom.app o)) =
        carry c o ≫ carry k _ ≫ carry r _ := fun r => by
    rw [Category.assoc, carry_natural, ← Category.assoc, carry_comp, Category.assoc]
    rfl
  refine Prod.ext ?_ ?_
  · exact (baseCompare_natural (carry c o) hn hm (key G.fst) (g := 𝟙 p)
      (by rw [lift_id, e]; exact Category.comp_id _)).trans (Category.comp_id _)
  · exact (baseCompare_natural (carry c o) hn' hm' (key G.snd) (g := 𝟙 q)
      (by rw [lift_id, e']; exact Category.comp_id _)).trans (Category.comp_id _)

/-- The comparisons with given picks are natural. -/
theorem picksIso_natural {D : {D : C // P D}} (a : D.1 ⟶ G.both.1) {o o' : F.obj D} (α : o ⟶ o')
    {p p' : F.obj G.left₀} {q q' : F.obj G.right₀}
    {n : (⟨D, o⟩ : F.Elements) ⟶ ⟨G.left₀, p⟩} {n' : (⟨D, o⟩ : F.Elements) ⟶ ⟨G.right₀, q⟩}
    {l : (⟨D, o'⟩ : F.Elements) ⟶ ⟨G.left₀, p'⟩} {l' : (⟨D, o'⟩ : F.Elements) ⟶ ⟨G.right₀, q'⟩}
    [IsIso (Hom.fibre n)] [IsIso (Hom.fibre n')] [IsIso (Hom.fibre l)] [IsIso (Hom.fibre l')]
    (hn : Hom.base n = a ≫ G.fst) (hn' : Hom.base n' = a ≫ G.snd) (hl : Hom.base l = a ≫ G.fst)
    (hl' : Hom.base l' = a ≫ G.snd) {f : p ⟶ p'} {g : q ⟶ q'}
    (hf : n ≫ lift f = lift α ≫ l) (hg : n' ≫ lift g = lift α ≫ l') :
    (G.bothValue B).map ((F.app a).map α) ≫ (G.picksIso B a o' l l' hl hl').hom =
      (G.picksIso B a o n n' hn hn').hom ≫ (Functor.uncurry.obj B).map
        (show (p, q) ⟶ (p', q') from (f, g)) := by
  refine (Functor.map_comp _ _ _).symm.trans
    ((congrArg (Functor.uncurry.obj B).map ?_).trans (Functor.map_comp _ _ _))
  have key : ∀ {X : {D : C // P D}} (r : G.both.1 ⟶ X.1),
      (carry a o ≫ carry r _) ≫ lift ((F.app r).map ((F.app a).map α)) =
        lift α ≫ carry a o' ≫ carry r _ := fun r => by
    rw [Category.assoc, carry_natural, ← Category.assoc, carry_natural, Category.assoc]
  exact Prod.ext (baseCompare_natural (lift α) hn hl (key G.fst) hf)
    (baseCompare_natural (lift α) hn' hl' (key G.snd) hg)

variable (Θ : G.intoRing B ≅ G.outRing B) {D : {D : C // P D}} (c : D.1 ⟶ G.three.1)
  (a b : D.1 ⟶ G.both.1) (ha : c ≫ G.left = a) (hb : c ≫ G.right = b)
  (o : F.obj D) {P₀ : F.obj G.left₀} {z : F.obj G.ring} {m : F.obj G.right₀}
  (n₀ : (⟨D, o⟩ : F.Elements) ⟶ ⟨G.left₀, P₀⟩) (nR : (⟨D, o⟩ : F.Elements) ⟶ ⟨G.ring, z⟩)
  (nM : (⟨D, o⟩ : F.Elements) ⟶ ⟨G.right₀, m⟩) [IsIso (Hom.fibre n₀)] [IsIso (Hom.fibre nR)]
  [IsIso (Hom.fibre nM)] (h₀ : Hom.base n₀ = c ≫ G.pickLeft) (hR : Hom.base nR = c ≫ G.pickRing)
  (hM : Hom.base nM = c ≫ G.pickRight)
  (gI : (⟨D, o⟩ : F.Elements) ⟶ ⟨G.right₀, (G.actIn.obj m).obj z⟩)
  (gO : (⟨D, o⟩ : F.Elements) ⟶ ⟨G.left₀, (G.actOut.obj P₀).obj z⟩) [IsIso (Hom.fibre gI)]
  [IsIso (Hom.fibre gO)] (hI : Hom.base gI = a ≫ G.snd) (hO : Hom.base gO = b ≫ G.fst)

include hR in
/-- The identification pulled back, at given picks. -/
theorem glueAt_theta_app
    (eI : ∀ f h₁ h₂, f = c ≫ G.toIn →
      gI = G.pairIn.toPair m z nM nR f h₁ h₂ ≫ G.pairIn.toAlong m z G.attachIn)
    (eO : ∀ f h₁ h₂, f = c ≫ G.toOut →
      gO = G.pairOut.toPair P₀ z n₀ nR f h₁ h₂ ≫ G.pairOut.toAlong P₀ z G.attachOut) :
    (glueAt (G.theta B Θ) c a b ha hb).hom.app o =
      (G.picksIso B a o n₀ gI (h₀.trans (by rw [← ha, Category.assoc, G.left_fst])) hI).hom ≫
        (Θ.app (P₀, m)).hom.app z ≫
          (G.picksIso B b o gO nM hO (hM.trans
            (by rw [← hb, Category.assoc, G.right_snd]))).inv := by
  let r₀ := fac (carry c o) n₀ G.pickLeft h₀.symm
  let rR := fac (carry c o) nR G.pickRing hR.symm
  let rM := fac (carry c o) nM G.pickRight hM.symm
  have : IsIso (Hom.fibre r₀) := isIso_fac _ _ _ _
  have : IsIso (Hom.fibre rR) := isIso_fac _ _ _ _
  have : IsIso (Hom.fibre rM) := isIso_fac _ _ _ _
  have cI : carry c o ≫ G.gluedIn _ rR rM rfl rfl = gI := by
    rw [eI (c ≫ G.toIn) (by rw [Category.assoc, G.toIn_fst, ← hM])
      (by rw [Category.assoc, G.toIn_snd, ← hR]) rfl, ← Category.assoc]
    refine congrArg (· ≫ _) ((G.pairIn.isPairing m z).hom_ext ?_ ?_)
    · rw [Category.assoc, G.pairIn.toPair_proj₁, G.pairIn.toPair_proj₁, comp_fac]
    · rw [Category.assoc, G.pairIn.toPair_proj₂, G.pairIn.toPair_proj₂, comp_fac]
  have cO : carry c o ≫ G.gluedOut _ r₀ rR rfl rfl = gO := by
    rw [eO (c ≫ G.toOut) (by rw [Category.assoc, G.toOut_fst, ← h₀])
      (by rw [Category.assoc, G.toOut_snd, ← hR]) rfl, ← Category.assoc]
    refine congrArg (· ≫ _) ((G.pairOut.isPairing P₀ z).hom_ext ?_ ?_)
    · rw [Category.assoc, G.pairOut.toPair_proj₁, G.pairOut.toPair_proj₁, comp_fac]
    · rw [Category.assoc, G.pairOut.toPair_proj₂, G.pairOut.toPair_proj₂, comp_fac]
  have h₁ := G.picksIso_comp B c G.left a ha o (m := r₀) (m' := G.gluedIn _ rR rM rfl rfl)
    G.left_fst.symm G.left_snd.symm (h₀.trans (by rw [← ha, Category.assoc, G.left_fst])) hI
    (comp_fac _ _ _ _) cI
  have h₂ := G.picksIso_comp B c G.right b hb o (m := G.gluedOut _ r₀ rR rfl rfl) (m' := rM)
    G.right_fst.symm G.right_snd.symm hO (hM.trans (by rw [← hb, Category.assoc, G.right_snd]))
    cO (comp_fac _ _ _ _)
  have e := G.theta_hom_app B Θ (n₀ := r₀) (nR := rR) (nM := rM) rfl rfl rfl
  refine Eq.trans ?_ (conj h₁ (μ' := (G.bothValue B).mapIso ((F.mapComp c G.right b hb).app o)) h₂
    (t := (Θ.app (P₀, m)).hom.app z))
  exact congrArg (_ ≫ ·) (congrArg (· ≫ _) e)
where
  conj {x₁ x₂ x₃ x₄ p₁ p₂ : T} {μ : x₁ ⟶ x₂} {μ' : x₃ ≅ x₄} {A : x₂ ≅ p₁} {A' : x₁ ≅ p₁}
      {B' : x₃ ≅ p₂} {B₀ : x₄ ≅ p₂} {t : p₁ ⟶ p₂} (h₁ : μ ≫ A.hom = A'.hom)
      (h₂ : μ'.hom ≫ B₀.hom = B'.hom) :
      μ ≫ (A.hom ≫ t ≫ B₀.inv) ≫ μ'.inv = A'.hom ≫ t ≫ B'.inv := by
    obtain rfl : μ' ≪≫ B₀ = B' := Iso.ext h₂
    simp [reassoc_of% h₁]

end RingOverlap

/-- The morphisms of two rings between a base and a marked object. -/
structure RingLayers (G : RingOverlap F) where
  /-- Two rings. -/
  rings : {D : C // P D}
  /-- Two rings are their pair, the outer one first. -/
  pairRings : F.Pairing G.ring G.ring rings
  /-- Two rings glued. -/
  glueRings : rings.1 ⟶ G.ring.1
  /-- The base, two rings and the marked object. -/
  four : {D : C // P D}
  /-- They are the base beside the outer ring and the marked object beside the inner one. -/
  pairFour : F.Pairing G.besideOut G.besideIn four
  /-- The two rings alone. -/
  toRings : four.1 ⟶ rings.1
  toRings_fst : toRings ≫ pairRings.fst = pairFour.fst ≫ G.pairOut.snd
  toRings_snd : toRings ≫ pairRings.snd = pairFour.snd ≫ G.pairIn.snd
  /-- The inner ring glued to the marked object. -/
  first : four.1 ⟶ G.three.1
  first_left : first ≫ G.pickLeft = pairFour.fst ≫ G.pairOut.fst
  first_ring : first ≫ G.pickRing = pairFour.fst ≫ G.pairOut.snd
  first_marked : first ≫ G.pickRight = pairFour.snd ≫ G.attachIn
  /-- The outer ring glued to the base. -/
  second : four.1 ⟶ G.three.1
  second_left : second ≫ G.pickLeft = pairFour.fst ≫ G.attachOut
  second_ring : second ≫ G.pickRing = pairFour.snd ≫ G.pairIn.snd
  second_marked : second ≫ G.pickRight = pairFour.snd ≫ G.pairIn.fst
  /-- The two rings glued. -/
  middle : four.1 ⟶ G.three.1
  middle_left : middle ≫ G.pickLeft = pairFour.fst ≫ G.pairOut.fst
  middle_ring : middle ≫ G.pickRing = toRings ≫ glueRings
  middle_marked : middle ≫ G.pickRight = pairFour.snd ≫ G.pairIn.fst
  first_right : first ≫ G.right = second ≫ G.left
  /-- Gluing in turn to the marked object is gluing two rings. -/
  leftPath : Path (first ≫ G.left) (middle ≫ G.left)
  leftPath_fst : ∀ t, leftPath t ≫ G.fst = pairFour.fst ≫ G.pairOut.fst
  /-- Gluing in turn to the base is gluing two rings. -/
  rightPath : Path (second ≫ G.right) (middle ≫ G.right)
  rightPath_snd : ∀ t, rightPath t ≫ G.snd = pairFour.snd ≫ G.pairIn.fst

namespace RingLayers

variable {G : RingOverlap F} (L : RingLayers G)

/-- The three layers. -/
@[simps]
def threeLayers : ThreeLayers G.both G.three L.four where
  left := G.left
  right := G.right
  first := L.first
  second := L.second
  middle := L.middle
  first_right := L.first_right
  leftPath := Path.Homotopic.Quotient.mk L.leftPath
  rightPath := Path.Homotopic.Quotient.mk L.rightPath

variable (P₀ : F.obj G.left₀) (z₁ z₂ : F.obj G.ring) (m : F.obj G.right₀)

/-- The value of the four. -/
abbrev fourObj : F.obj L.four :=
  L.pairFour.value.obj (G.pairOut.value.obj (P₀, z₁), G.pairIn.value.obj (m, z₂))

/-- The element of the four. -/
abbrev fourPt : F.Elements :=
  ⟨L.four, L.fourObj P₀ z₁ z₂ m⟩

/-- Its base. -/
abbrev atBase : L.fourPt P₀ z₁ z₂ m ⟶ ⟨G.left₀, P₀⟩ :=
  L.pairFour.proj₁ _ _ ≫ G.pairOut.proj₁ P₀ z₁

/-- Its outer ring. -/
abbrev atOuter : L.fourPt P₀ z₁ z₂ m ⟶ ⟨G.ring, z₁⟩ :=
  L.pairFour.proj₁ _ _ ≫ G.pairOut.proj₂ P₀ z₁

/-- Its inner ring. -/
abbrev atInner : L.fourPt P₀ z₁ z₂ m ⟶ ⟨G.ring, z₂⟩ :=
  L.pairFour.proj₂ _ _ ≫ G.pairIn.proj₂ m z₂

/-- Its marked object. -/
abbrev atMarked : L.fourPt P₀ z₁ z₂ m ⟶ ⟨G.right₀, m⟩ :=
  L.pairFour.proj₂ _ _ ≫ G.pairIn.proj₁ m z₂

/-- The base with the outer ring glued. -/
abbrev atGluedBase : L.fourPt P₀ z₁ z₂ m ⟶ ⟨G.left₀, (G.actOut.obj P₀).obj z₁⟩ :=
  L.pairFour.proj₁ _ _ ≫ G.pairOut.toAlong P₀ z₁ G.attachOut

/-- The marked object with the inner ring glued. -/
abbrev atGluedMarked : L.fourPt P₀ z₁ z₂ m ⟶ ⟨G.right₀, (G.actIn.obj m).obj z₂⟩ :=
  L.pairFour.proj₂ _ _ ≫ G.pairIn.toAlong m z₂ G.attachIn

instance isIso_atOuter : IsIso (Hom.fibre (L.atOuter P₀ z₁ z₂ m)) :=
  isIso_fibre_comp' _ _

instance isIso_atInner : IsIso (Hom.fibre (L.atInner P₀ z₁ z₂ m)) :=
  isIso_fibre_comp' _ _

/-- The product of two rings. -/
abbrev mul : F.obj G.ring ⥤ F.obj G.ring ⥤ F.obj G.ring :=
  L.pairRings.along L.glueRings

/-- The product of the rings of the four. -/
def atProduct : L.fourPt P₀ z₁ z₂ m ⟶ ⟨G.ring, (L.mul.obj z₁).obj z₂⟩ :=
  L.pairRings.toPair z₁ z₂ (L.atOuter P₀ z₁ z₂ m) (L.atInner P₀ z₁ z₂ m) L.toRings L.toRings_fst
      L.toRings_snd ≫
    L.pairRings.toAlong z₁ z₂ L.glueRings

theorem atProduct_base : Hom.base (L.atProduct P₀ z₁ z₂ m) = L.middle ≫ G.pickRing :=
  L.middle_ring.symm

instance isIso_atProduct : IsIso (Hom.fibre (L.atProduct P₀ z₁ z₂ m)) :=
  have : IsIso (Hom.fibre (L.pairRings.toPair z₁ z₂ (L.atOuter P₀ z₁ z₂ m)
      (L.atInner P₀ z₁ z₂ m) L.toRings L.toRings_fst L.toRings_snd)) :=
    L.pairRings.isIso_toPair _ _ _ _ _ _ _
  isIso_fibre_comp' _ _

/-- Both rings glued to the marked object in turn. -/
def inTwice : L.fourPt P₀ z₁ z₂ m ⟶ ⟨G.right₀, (G.actIn.obj ((G.actIn.obj m).obj z₂)).obj z₁⟩ :=
  G.pairIn.toPair _ z₁ (L.atGluedMarked P₀ z₁ z₂ m) (L.atOuter P₀ z₁ z₂ m) (L.first ≫ G.toIn)
      (by rw [Category.assoc, G.toIn_fst, L.first_marked]; rfl)
      (by rw [Category.assoc, G.toIn_snd, L.first_ring]; rfl) ≫
    G.pairIn.toAlong _ z₁ G.attachIn

/-- The product of the rings glued to the marked object. -/
def inProduct : L.fourPt P₀ z₁ z₂ m ⟶ ⟨G.right₀, (G.actIn.obj m).obj ((L.mul.obj z₁).obj z₂)⟩ :=
  G.pairIn.toPair m _ (L.atMarked P₀ z₁ z₂ m) (L.atProduct P₀ z₁ z₂ m) (L.middle ≫ G.toIn)
      (by rw [Category.assoc, G.toIn_fst, L.middle_marked]; rfl)
      (by rw [Category.assoc, G.toIn_snd, L.atProduct_base]) ≫
    G.pairIn.toAlong m _ G.attachIn

/-- Both rings glued to the base in turn. -/
def outTwice : L.fourPt P₀ z₁ z₂ m ⟶ ⟨G.left₀, (G.actOut.obj ((G.actOut.obj P₀).obj z₁)).obj z₂⟩ :=
  G.pairOut.toPair _ z₂ (L.atGluedBase P₀ z₁ z₂ m) (L.atInner P₀ z₁ z₂ m) (L.second ≫ G.toOut)
      (by rw [Category.assoc, G.toOut_fst, L.second_left]; rfl)
      (by rw [Category.assoc, G.toOut_snd, L.second_ring]; rfl) ≫
    G.pairOut.toAlong _ z₂ G.attachOut

/-- The product of the rings glued to the base. -/
def outProduct : L.fourPt P₀ z₁ z₂ m ⟶ ⟨G.left₀, (G.actOut.obj P₀).obj ((L.mul.obj z₁).obj z₂)⟩ :=
  G.pairOut.toPair P₀ _ (L.atBase P₀ z₁ z₂ m) (L.atProduct P₀ z₁ z₂ m) (L.middle ≫ G.toOut)
      (by rw [Category.assoc, G.toOut_fst, L.middle_left]; rfl)
      (by rw [Category.assoc, G.toOut_snd, L.atProduct_base]) ≫
    G.pairOut.toAlong P₀ _ G.attachOut

instance isIso_inTwice : IsIso (Hom.fibre (L.inTwice P₀ z₁ z₂ m)) :=
  Elements.isIso_comp_fibre _ _ _

instance isIso_inProduct : IsIso (Hom.fibre (L.inProduct P₀ z₁ z₂ m)) :=
  Elements.isIso_comp_fibre _ _ _

instance isIso_outTwice : IsIso (Hom.fibre (L.outTwice P₀ z₁ z₂ m)) :=
  Elements.isIso_comp_fibre _ _ _

instance isIso_outProduct : IsIso (Hom.fibre (L.outProduct P₀ z₁ z₂ m)) :=
  Elements.isIso_comp_fibre _ _ _

theorem inTwice_base : Hom.base (L.inTwice P₀ z₁ z₂ m) = (L.first ≫ G.left) ≫ G.snd := by
  rw [Category.assoc, G.left_snd, ← Category.assoc]
  rfl

theorem inProduct_base : Hom.base (L.inProduct P₀ z₁ z₂ m) = (L.middle ≫ G.left) ≫ G.snd := by
  rw [Category.assoc, G.left_snd, ← Category.assoc]
  rfl

theorem outTwice_base : Hom.base (L.outTwice P₀ z₁ z₂ m) = (L.second ≫ G.right) ≫ G.fst := by
  rw [Category.assoc, G.right_fst, ← Category.assoc]
  rfl

theorem outProduct_base : Hom.base (L.outProduct P₀ z₁ z₂ m) = (L.middle ≫ G.right) ≫ G.fst := by
  rw [Category.assoc, G.right_fst, ← Category.assoc]
  rfl

/-- Two rings glued to the marked object in turn are their product glued. -/
def inTurn : (G.actIn.obj ((G.actIn.obj m).obj z₂)).obj z₁ ≅
    (G.actIn.obj m).obj ((L.mul.obj z₁).obj z₂) :=
  pathCompare (L.inTwice P₀ z₁ z₂ m) (L.inProduct P₀ z₁ z₂ m)
    (pathPostcomp hC L.leftPath G.snd (L.inTwice_base P₀ z₁ z₂ m).symm
      (L.inProduct_base P₀ z₁ z₂ m).symm)

/-- Two rings glued to the base in turn are their product glued. -/
def outTurn : (G.actOut.obj ((G.actOut.obj P₀).obj z₁)).obj z₂ ≅
    (G.actOut.obj P₀).obj ((L.mul.obj z₁).obj z₂) :=
  pathCompare (L.outTwice P₀ z₁ z₂ m) (L.outProduct P₀ z₁ z₂ m)
    (pathPostcomp hC L.rightPath G.fst (L.outTwice_base P₀ z₁ z₂ m).symm
      (L.outProduct_base P₀ z₁ z₂ m).symm)

variable {T : Type uE} [Category.{w} T] (B : F.obj G.left₀ ⥤ F.obj G.right₀ ⥤ T)
  (Θ : G.intoRing B ≅ G.outRing B)

/-- The law of the shift at two rings: shifting them in turn is shifting their product. -/
def LawAt : Prop :=
  (Θ.app (P₀, (G.actIn.obj m).obj z₂)).hom.app z₁ ≫
      (Θ.app ((G.actOut.obj P₀).obj z₁, m)).hom.app z₂ ≫
        (B.map (L.outTurn P₀ z₁ z₂ m).hom).app m =
    (B.obj P₀).map (L.inTurn P₀ z₁ z₂ m).hom ≫
      (Θ.app (P₀, m)).hom.app ((L.mul.obj z₁).obj z₂)

theorem first_toOut : L.first ≫ G.toOut = L.pairFour.fst :=
  G.pairOut.base_ext _ _ (by rw [Category.assoc, G.toOut_fst, L.first_left])
    (by rw [Category.assoc, G.toOut_snd, L.first_ring])

theorem second_toIn : L.second ≫ G.toIn = L.pairFour.snd :=
  G.pairIn.base_ext _ _ (by rw [Category.assoc, G.toIn_fst, L.second_marked])
    (by rw [Category.assoc, G.toIn_snd, L.second_ring])

variable {P₀ z₁ z₂ m} in
/-- The law of the shift is the cocycle law at an element. -/
theorem cocycle_app_of_lawAt (h : L.LawAt P₀ z₁ z₂ m B Θ) :
    (glueAt (G.theta B Θ) L.first (L.first ≫ G.left) (L.first ≫ G.right) rfl rfl ≪≫
        glueAt (G.theta B Θ) L.second (L.first ≫ G.right) (L.second ≫ G.right)
          L.first_right.symm rfl).hom.app (L.fourObj P₀ z₁ z₂ m) =
      (F.moveIso (G.bothValue B) (Path.Homotopic.Quotient.mk L.leftPath) ≪≫
        glueAt (G.theta B Θ) L.middle (L.middle ≫ G.left) (L.middle ≫ G.right) rfl rfl ≪≫
          (F.moveIso (G.bothValue B) (Path.Homotopic.Quotient.mk L.rightPath)).symm).hom.app
            (L.fourObj P₀ z₁ z₂ m) := by
  let o := L.fourObj P₀ z₁ z₂ m
  have bM : Hom.base (L.atMarked P₀ z₁ z₂ m) = L.second ≫ G.pickRight := L.second_marked.symm
  have bP : Hom.base (L.atBase P₀ z₁ z₂ m) = L.first ≫ G.pickLeft := L.first_left.symm
  have h₁ := G.glueAt_theta_app B Θ L.first _ _ rfl rfl o (L.atBase P₀ z₁ z₂ m)
    (L.atOuter P₀ z₁ z₂ m) (L.atGluedMarked P₀ z₁ z₂ m) bP L.first_ring.symm L.first_marked.symm
    (L.inTwice P₀ z₁ z₂ m) (L.atGluedBase P₀ z₁ z₂ m) (L.inTwice_base P₀ z₁ z₂ m)
    (by rw [Category.assoc, G.right_fst, ← Category.assoc, L.first_toOut]; rfl)
    (fun f _ _ e => by subst e; rfl) (fun f _ _ e => congrArg (· ≫ _)
      ((G.pairOut.isPairing P₀ z₁).hom_ext (G.pairOut.toPair_proj₁ _ _ _ _ _ _ _).symm
        (G.pairOut.toPair_proj₂ _ _ _ _ _ _ _).symm))
  have h₂ := G.glueAt_theta_app B Θ L.second (L.first ≫ G.right) _ L.first_right.symm rfl o
    (L.atGluedBase P₀ z₁ z₂ m) (L.atInner P₀ z₁ z₂ m) (L.atMarked P₀ z₁ z₂ m) L.second_left.symm
    L.second_ring.symm bM (L.atGluedMarked P₀ z₁ z₂ m) (L.outTwice P₀ z₁ z₂ m)
    (by rw [L.first_right, Category.assoc, G.left_snd, ← Category.assoc, L.second_toIn]; rfl)
    (L.outTwice_base P₀ z₁ z₂ m) (fun f _ _ e => congrArg (· ≫ _)
      ((G.pairIn.isPairing m z₂).hom_ext (G.pairIn.toPair_proj₁ _ _ _ _ _ _ _).symm
        (G.pairIn.toPair_proj₂ _ _ _ _ _ _ _).symm))
    (fun f _ _ e => by subst e; rfl)
  have h₃ := G.glueAt_theta_app B Θ L.middle _ _ rfl rfl o (L.atBase P₀ z₁ z₂ m)
    (L.atProduct P₀ z₁ z₂ m) (L.atMarked P₀ z₁ z₂ m) L.middle_left.symm (L.atProduct_base _ _ _ _)
    L.middle_marked.symm (L.inProduct P₀ z₁ z₂ m) (L.outProduct P₀ z₁ z₂ m)
    (L.inProduct_base P₀ z₁ z₂ m) (L.outProduct_base P₀ z₁ z₂ m)
    (fun f _ _ e => by subst e; rfl) (fun f _ _ e => by subst e; rfl)
  -- the two ways of gluing, compared
  have hl : (F.moveIso (G.bothValue B) (Path.Homotopic.Quotient.mk L.leftPath)).hom.app o ≫
      (G.picksIso B (L.middle ≫ G.left) o (L.atBase P₀ z₁ z₂ m) (L.inProduct P₀ z₁ z₂ m)
        (by rw [Category.assoc, G.left_fst, L.middle_left]; rfl)
        (L.inProduct_base P₀ z₁ z₂ m)).hom =
      (G.picksIso B (L.first ≫ G.left) o (L.atBase P₀ z₁ z₂ m) (L.inTwice P₀ z₁ z₂ m)
        (by rw [Category.assoc, G.left_fst, L.first_left]; rfl)
        (L.inTwice_base P₀ z₁ z₂ m)).hom ≫ (B.obj P₀).map (L.inTurn P₀ z₁ z₂ m).hom := by
    have e₁ := map_path_baseCompare o L.leftPath G.fst (L.atBase P₀ z₁ z₂ m)
      (L.atBase P₀ z₁ z₂ m) (by rw [Category.assoc, G.left_fst, L.first_left]; rfl)
      (by rw [Category.assoc, G.left_fst, L.middle_left]; rfl) (Path.refl _)
      fun t => (L.leftPath_fst t).symm
    rw [pathCompare_refl] at e₁
    have e₂ := map_path_baseCompare o L.leftPath G.snd (L.inTwice P₀ z₁ z₂ m)
      (L.inProduct P₀ z₁ z₂ m) (L.inTwice_base P₀ z₁ z₂ m) (L.inProduct_base P₀ z₁ z₂ m)
      (pathPostcomp hC L.leftPath G.snd (L.inTwice_base P₀ z₁ z₂ m).symm
        (L.inProduct_base P₀ z₁ z₂ m).symm) fun t => rfl
    exact move_picks B (Prod.ext e₁ e₂)
  have hr : (F.moveIso (G.bothValue B) (Path.Homotopic.Quotient.mk L.rightPath)).hom.app o ≫
      (G.picksIso B (L.middle ≫ G.right) o (L.outProduct P₀ z₁ z₂ m) (L.atMarked P₀ z₁ z₂ m)
        (L.outProduct_base P₀ z₁ z₂ m)
        (by rw [Category.assoc, G.right_snd, L.middle_marked]; rfl)).hom =
      (G.picksIso B (L.second ≫ G.right) o (L.outTwice P₀ z₁ z₂ m) (L.atMarked P₀ z₁ z₂ m)
        (L.outTwice_base P₀ z₁ z₂ m)
        (by rw [Category.assoc, G.right_snd, L.second_marked]; rfl)).hom ≫
          (B.map (L.outTurn P₀ z₁ z₂ m).hom).app m := by
    have e₁ := map_path_baseCompare o L.rightPath G.fst (L.outTwice P₀ z₁ z₂ m)
      (L.outProduct P₀ z₁ z₂ m) (L.outTwice_base P₀ z₁ z₂ m) (L.outProduct_base P₀ z₁ z₂ m)
      (pathPostcomp hC L.rightPath G.fst (L.outTwice_base P₀ z₁ z₂ m).symm
        (L.outProduct_base P₀ z₁ z₂ m).symm) fun t => rfl
    have e₂ := map_path_baseCompare o L.rightPath G.snd (L.atMarked P₀ z₁ z₂ m)
      (L.atMarked P₀ z₁ z₂ m) (by rw [Category.assoc, G.right_snd, L.second_marked]; rfl)
      (by rw [Category.assoc, G.right_snd, L.middle_marked]; rfl) (Path.refl _)
      fun t => (L.rightPath_snd t).symm
    rw [pathCompare_refl] at e₂
    exact move_picks' B (Prod.ext e₁ e₂)
  simp only [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom]
  rw [h₁, h₂, h₃]
  exact assemble (Q := (F.moveIso (G.bothValue B)
    (Path.Homotopic.Quotient.mk L.rightPath)).app o) hl hr h
where
  move_picks {X Y : Type (w + 1)} [Category.{w} X] [Category.{w} Y] (B : X ⥤ Y ⥤ T) {P : X}
      {u v : X × Y} {M M' : Y} {α : u ⟶ v} {A : u ≅ (P, M)} {A' : v ≅ (P, M')} {β : M ⟶ M'}
      (e : α ≫ A'.hom = A.hom ≫ (show (P, M) ⟶ (P, M') from (𝟙 P, β))) :
      (Functor.uncurry.obj B).map α ≫ (Functor.uncurry.obj B).map A'.hom =
        (Functor.uncurry.obj B).map A.hom ≫ (B.obj P).map β := by
    rw [← Functor.map_comp, e, Functor.map_comp]
    simp
  move_picks' {X Y : Type (w + 1)} [Category.{w} X] [Category.{w} Y] (B : X ⥤ Y ⥤ T) {R R' : X}
      {u v : X × Y} {M : Y} {α : u ⟶ v} {A : u ≅ (R, M)} {A' : v ≅ (R', M)} {β : R ⟶ R'}
      (e : α ≫ A'.hom = A.hom ≫ (show (R, M) ⟶ (R', M) from (β, 𝟙 M))) :
      (Functor.uncurry.obj B).map α ≫ (Functor.uncurry.obj B).map A'.hom =
        (Functor.uncurry.obj B).map A.hom ≫ (B.map β).app M := by
    rw [← Functor.map_comp, e, Functor.map_comp]
    simp
  assemble {a₁ a₂ a₃ a₄ a₅ p₁ p₂ p₃ p₄ p₅ : T} {A : a₁ ⟶ p₁} {M₂ : a₂ ≅ p₂} {B₃ : a₃ ≅ p₃}
      {X₁ : p₁ ⟶ p₂} {X₂ : p₂ ⟶ p₃} {Lp : a₁ ⟶ a₄} {A' : a₄ ⟶ p₄} {α : p₁ ⟶ p₄}
      {X₃ : p₄ ⟶ p₅} {B₄ : a₅ ≅ p₅} {Q : a₃ ≅ a₅} {β : p₃ ⟶ p₅}
      (hl : Lp ≫ A' = A ≫ α) (hr : Q.hom ≫ B₄.hom = B₃.hom ≫ β)
      (h : X₁ ≫ X₂ ≫ β = α ≫ X₃) :
      (A ≫ X₁ ≫ M₂.inv) ≫ M₂.hom ≫ X₂ ≫ B₃.inv =
        Lp ≫ (A' ≫ X₃ ≫ B₄.inv) ≫ Q.inv := by
    obtain rfl : β = B₃.inv ≫ Q.hom ≫ B₄.hom := (Iso.eq_inv_comp _).2 hr.symm
    simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hl, ← reassoc_of% h,
      Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

/-- The object of the four, as a functor of the two rings. -/
abbrev fourRings (P₀ : F.obj G.left₀) (m : F.obj G.right₀) :
    F.obj G.ring ⥤ F.obj G.ring ⥤ F.obj L.four :=
  Functor.curry.obj
    (((Functor.curry.obj G.pairOut.value).obj P₀).prod ((Functor.curry.obj G.pairIn.value).obj m) ⋙
      L.pairFour.value)

/-- A map of the rings, on the elements. -/
abbrev fourLift {z₁ z₁' z₂ z₂' : F.obj G.ring} (P₀ : F.obj G.left₀) (g₁ : z₁ ⟶ z₁')
    (g₂ : z₂ ⟶ z₂') (m : F.obj G.right₀) : L.fourPt P₀ z₁ z₂ m ⟶ L.fourPt P₀ z₁' z₂' m :=
  L.pairFour.liftMap (G.pairOut.value.map (show (P₀, z₁) ⟶ (P₀, z₁') from (𝟙 P₀, g₁)))
    (G.pairIn.value.map (show (m, z₂) ⟶ (m, z₂') from (𝟙 m, g₂)))

section Natural

variable {P₀ m} {z₁' z₂' : F.obj G.ring} {z₁ z₂} (g₁ : z₁ ⟶ z₁') (g₂ : z₂ ⟶ z₂')

theorem atBase_natural :
    L.atBase P₀ z₁ z₂ m ≫ lift (𝟙 P₀) = L.fourLift P₀ g₁ g₂ m ≫ L.atBase P₀ z₁' z₂' m := by
  rw [L.pairFour.liftMap_proj₁_assoc, G.pairOut.liftMap_proj₁, Category.assoc]

theorem atOuter_natural :
    L.atOuter P₀ z₁ z₂ m ≫ lift g₁ = L.fourLift P₀ g₁ g₂ m ≫ L.atOuter P₀ z₁' z₂' m := by
  rw [L.pairFour.liftMap_proj₁_assoc, G.pairOut.liftMap_proj₂, Category.assoc]

theorem atInner_natural :
    L.atInner P₀ z₁ z₂ m ≫ lift g₂ = L.fourLift P₀ g₁ g₂ m ≫ L.atInner P₀ z₁' z₂' m := by
  rw [L.pairFour.liftMap_proj₂_assoc, G.pairIn.liftMap_proj₂, Category.assoc]

theorem atMarked_natural :
    L.atMarked P₀ z₁ z₂ m ≫ lift (𝟙 m) = L.fourLift P₀ g₁ g₂ m ≫ L.atMarked P₀ z₁' z₂' m := by
  rw [L.pairFour.liftMap_proj₂_assoc, G.pairIn.liftMap_proj₁, Category.assoc]

theorem atGluedBase_natural :
    L.atGluedBase P₀ z₁ z₂ m ≫ lift ((G.actOut.obj P₀).map g₁) =
      L.fourLift P₀ g₁ g₂ m ≫ L.atGluedBase P₀ z₁' z₂' m := by
  rw [L.pairFour.liftMap_proj₁_assoc, G.pairOut.liftMap_id_toAlong, Category.assoc]

theorem atGluedMarked_natural :
    L.atGluedMarked P₀ z₁ z₂ m ≫ lift ((G.actIn.obj m).map g₂) =
      L.fourLift P₀ g₁ g₂ m ≫ L.atGluedMarked P₀ z₁' z₂' m := by
  rw [L.pairFour.liftMap_proj₂_assoc, G.pairIn.liftMap_id_toAlong, Category.assoc]

theorem inTwice_natural :
    L.inTwice P₀ z₁ z₂ m ≫ lift ((G.actIn.map ((G.actIn.obj m).map g₂)).app z₁ ≫
        (G.actIn.obj _).map g₁) =
      L.fourLift P₀ g₁ g₂ m ≫ L.inTwice P₀ z₁' z₂' m :=
  G.pairIn.toPair_toAlong_natural G.attachIn _ _ _ _ _ (Category.id_comp _).symm
    (L.atGluedMarked_natural g₁ g₂) (L.atOuter_natural g₁ g₂)

theorem outTwice_natural :
    L.outTwice P₀ z₁ z₂ m ≫ lift ((G.actOut.map ((G.actOut.obj P₀).map g₁)).app z₂ ≫
        (G.actOut.obj _).map g₂) =
      L.fourLift P₀ g₁ g₂ m ≫ L.outTwice P₀ z₁' z₂' m :=
  G.pairOut.toPair_toAlong_natural G.attachOut _ _ _ _ _ (Category.id_comp _).symm
    (L.atGluedBase_natural g₁ g₂) (L.atInner_natural g₁ g₂)

end Natural

/-- The value of the first composite at the four, as the ring glued twice to the marked object. -/
def inTwiceIso (P₀ : F.obj G.left₀) (z₁ z₂ : F.obj G.ring) (m : F.obj G.right₀) :
    (F.app (L.first ≫ G.left) ⋙ G.bothValue B).obj (L.fourObj P₀ z₁ z₂ m) ≅
      (B.obj P₀).obj ((G.actIn.obj ((G.actIn.obj m).obj z₂)).obj z₁) :=
  G.picksIso B _ _ (L.atBase P₀ z₁ z₂ m) (L.inTwice P₀ z₁ z₂ m)
    (by rw [Category.assoc, G.left_fst, L.first_left]; rfl) (L.inTwice_base P₀ z₁ z₂ m)

/-- The value of the last composite at the four, as the ring glued twice to the base. -/
def outTwiceIso (P₀ : F.obj G.left₀) (z₁ z₂ : F.obj G.ring) (m : F.obj G.right₀) :
    (F.app (L.second ≫ G.right) ⋙ G.bothValue B).obj (L.fourObj P₀ z₁ z₂ m) ≅
      (B.obj ((G.actOut.obj ((G.actOut.obj P₀).obj z₁)).obj z₂)).obj m :=
  G.picksIso B _ _ (L.outTwice P₀ z₁ z₂ m) (L.atMarked P₀ z₁ z₂ m) (L.outTwice_base P₀ z₁ z₂ m)
    (by rw [Category.assoc, G.right_snd, L.second_marked]; rfl)

/-- The cocycle law follows from the law of the shift. -/
theorem isLayerCocycle (h : ∀ P₀ z₁ z₂ m, L.LawAt P₀ z₁ z₂ m B Θ) :
    L.threeLayers.IsLayerCocycle (G.bothValue B) (G.theta B Θ) :=
  Iso.ext (natTrans_ext_four fun P₀ z₁ z₂ m => L.cocycle_app_of_lawAt B Θ (h P₀ z₁ z₂ m))
where
  natTrans_ext_four {Φ Φ' : F.obj L.four ⥤ T} {η η' : Φ ⟶ Φ'}
      (h : ∀ P₀ z₁ z₂ m, η.app (L.fourObj P₀ z₁ z₂ m) = η'.app (L.fourObj P₀ z₁ z₂ m)) :
      η = η' :=
    NatTrans.ext (funext fun o => by
      let q := ((F.app L.pairFour.fst).prod' (F.app L.pairFour.snd))
      let qO := ((F.app G.pairOut.fst).prod' (F.app G.pairOut.snd))
      let qI := ((F.app G.pairIn.fst).prod' (F.app G.pairIn.snd))
      let i : o ≅ L.fourObj (qO.obj (q.obj o).1).1 (qO.obj (q.obj o).1).2 (qI.obj (q.obj o).2).2
          (qI.obj (q.obj o).2).1 :=
        q.asEquivalence.unitIso.app o ≪≫ L.pairFour.value.mapIso
          (Iso.prod (qO.asEquivalence.unitIso.app _) (qI.asEquivalence.unitIso.app _))
      rw [← cancel_mono (Φ'.map i.hom), ← η.naturality, ← η'.naturality, h])

/-- The value of the first composite, natural in the two rings. -/
theorem inTwiceIso_natural {P₀ : F.obj G.left₀} {z₁ z₁' z₂ z₂' : F.obj G.ring} {m : F.obj G.right₀}
    (g₁ : z₁ ⟶ z₁') (g₂ : z₂ ⟶ z₂') :
    (F.app (L.first ≫ G.left) ⋙ G.bothValue B).map (L.pairFour.value.map
        (show (_, _) ⟶ (_, _) from
          (G.pairOut.value.map (show (P₀, z₁) ⟶ (P₀, z₁') from (𝟙 P₀, g₁)),
            G.pairIn.value.map (show (m, z₂) ⟶ (m, z₂') from (𝟙 m, g₂))))) ≫
        (L.inTwiceIso B P₀ z₁' z₂' m).hom =
      (L.inTwiceIso B P₀ z₁ z₂ m).hom ≫ (B.obj P₀).map
        ((G.actIn.map ((G.actIn.obj m).map g₂)).app z₁ ≫ (G.actIn.obj _).map g₁) := by
  refine (G.picksIso_natural B _ _ _ _ _ _ (L.atBase_natural g₁ g₂)
    (L.inTwice_natural g₁ g₂)).trans (congrArg (_ ≫ ·) ?_)
  simp [Functor.uncurry_obj_map]

/-- The value of the last composite, natural in the two rings. -/
theorem outTwiceIso_natural {P₀ : F.obj G.left₀} {z₁ z₁' z₂ z₂' : F.obj G.ring}
    {m : F.obj G.right₀} (g₁ : z₁ ⟶ z₁') (g₂ : z₂ ⟶ z₂') :
    (F.app (L.second ≫ G.right) ⋙ G.bothValue B).map (L.pairFour.value.map
        (show (_, _) ⟶ (_, _) from
          (G.pairOut.value.map (show (P₀, z₁) ⟶ (P₀, z₁') from (𝟙 P₀, g₁)),
            G.pairIn.value.map (show (m, z₂) ⟶ (m, z₂') from (𝟙 m, g₂))))) ≫
        (L.outTwiceIso B P₀ z₁' z₂' m).hom =
      (L.outTwiceIso B P₀ z₁ z₂ m).hom ≫ (B.map
        ((G.actOut.map ((G.actOut.obj P₀).map g₁)).app z₂ ≫ (G.actOut.obj _).map g₂)).app m := by
  refine (G.picksIso_natural B _ _ _ _ _ _ (L.outTwice_natural g₁ g₂)
    (L.atMarked_natural g₁ g₂)).trans (congrArg (_ ≫ ·) ?_)
  simp [Functor.uncurry_obj_map]

variable {C' : Type*} [Category C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)] {hC' : ContinuousComp C'}
  {P' : C' → Prop} {F' : DiskFunctor.{w, w + 1} hC' P'}

/-- The cocycle law follows from the law of the shift at the legs of a cocone which determines
the rings glued once and twice. -/
theorem isLayerCocycle_of_legs {M : C'} {c : F'.PathCocone M (F.obj G.ring)}
    (h₁ : ∀ (p p' : F.obj G.left₀ × F.obj G.right₀) z, c.Determines ((G.intoRing B).obj p)
      (G.actOut.obj p'.1 ⋙ G.actOut.flip.obj z ⋙ B.flip.obj p'.2))
    (h₂ : ∀ (p p' : F.obj G.left₀ × F.obj G.right₀) z, c.Determines
      (G.actIn.obj p.2 ⋙ G.actIn.flip.obj z ⋙ B.obj p.1)
      ((G.outRing B).obj p'))
    (h : ∀ P₀ m U u x V v y,
      L.LawAt P₀ ((c.cocone.leg U u).obj x) ((c.cocone.leg V v).obj y) m B Θ) :
    L.threeLayers.IsLayerCocycle (G.bothValue B) (G.theta B Θ) := by
  refine Iso.ext (isLayerCocycle.natTrans_ext_four L fun P₀ z₁ z₂ m => ?_)
  have key : ∀ U u x z₂, _ := fun U u x => congr_app (DiskFunctor.PathCocone.Determines.hom_ext
    (c := c) ((h₂ (P₀, m) ((G.actOut.obj P₀).obj ((c.cocone.leg U u).obj x), m)
      ((c.cocone.leg U u).obj x)).congr_functor
        (NatIso.ofComponents (fun z => (L.inTwiceIso B P₀ ((c.cocone.leg U u).obj x) z m).symm)
          (fun {z z'} g => inv_natural (inNatural₂ P₀ ((c.cocone.leg U u).obj x) g m)) :
            _ ≅ (L.fourRings P₀ m).obj ((c.cocone.leg U u).obj x) ⋙
              F.app (L.first ≫ G.left) ⋙ G.bothValue B)
        (NatIso.ofComponents (fun z => (L.outTwiceIso B P₀ ((c.cocone.leg U u).obj x) z m).symm)
          (fun {z z'} g => inv_natural (outNatural₂ P₀ ((c.cocone.leg U u).obj x) g m)) :
            _ ≅ (L.fourRings P₀ m).obj ((c.cocone.leg U u).obj x) ⋙
              F.app (L.second ≫ G.right) ⋙ G.bothValue B))
      (θ := Functor.whiskerLeft ((L.fourRings P₀ m).obj ((c.cocone.leg U u).obj x))
        (glueAt (G.theta B Θ) L.first (L.first ≫ G.left) (L.first ≫ G.right) rfl rfl ≪≫
          glueAt (G.theta B Θ) L.second (L.first ≫ G.right) (L.second ≫ G.right)
            L.first_right.symm rfl).hom)
      (θ' := Functor.whiskerLeft ((L.fourRings P₀ m).obj ((c.cocone.leg U u).obj x))
        (F.moveIso (G.bothValue B) (Path.Homotopic.Quotient.mk L.leftPath) ≪≫
          glueAt (G.theta B Θ) L.middle (L.middle ≫ G.left) (L.middle ≫ G.right) rfl rfl ≪≫
            (F.moveIso (G.bothValue B) (Path.Homotopic.Quotient.mk L.rightPath)).symm).hom)
      fun V v y => L.cocycle_app_of_lawAt B Θ (h P₀ m U u x V v y))
  exact congr_app (DiskFunctor.PathCocone.Determines.hom_ext (c := c)
    ((h₁ (P₀, (G.actIn.obj m).obj z₂) (P₀, m) z₂).congr_functor
      (NatIso.ofComponents (fun z => (L.inTwiceIso B P₀ z z₂ m).symm)
        (fun {z z'} g => inv_natural (inNatural₁ P₀ g z₂ m)) :
          _ ≅ (L.fourRings P₀ m).flip.obj z₂ ⋙ F.app (L.first ≫ G.left) ⋙ G.bothValue B)
      (NatIso.ofComponents (fun z => (L.outTwiceIso B P₀ z z₂ m).symm)
        (fun {z z'} g => inv_natural (outNatural₁ P₀ g z₂ m)) :
          _ ≅ (L.fourRings P₀ m).flip.obj z₂ ⋙ F.app (L.second ≫ G.right) ⋙ G.bothValue B))
    (θ := Functor.whiskerLeft ((L.fourRings P₀ m).flip.obj z₂) _)
    (θ' := Functor.whiskerLeft ((L.fourRings P₀ m).flip.obj z₂) _)
    fun U u x => key U u x z₂) z₁
where
  inv_natural {D : Type uE} [Category.{w} D] {a b a' b' : D} {p : a ⟶ b} {q : a' ⟶ b'}
      {i : a ≅ a'} {j : b ≅ b'} (e : p ≫ j.hom = i.hom ≫ q) : q ≫ j.symm.hom = i.symm.hom ≫ p := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, ← e, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  inNatural₂ (P₀ : F.obj G.left₀) (z₁ : F.obj G.ring) {z z' : F.obj G.ring} (g : z ⟶ z')
      (m : F.obj G.right₀) :
      (F.app (L.first ≫ G.left) ⋙ G.bothValue B).map (((L.fourRings P₀ m).obj z₁).map g) ≫
          (L.inTwiceIso B P₀ z₁ z' m).hom =
        (L.inTwiceIso B P₀ z₁ z m).hom ≫
          (B.obj P₀).map ((G.actIn.map ((G.actIn.obj m).map g)).app z₁) := by
    refine Eq.trans ?_ ((L.inTwiceIso_natural B (P₀ := P₀) (m := m) (𝟙 z₁) g).trans ?_)
    · rfl
    · simp
  outNatural₂ (P₀ : F.obj G.left₀) (z₁ : F.obj G.ring) {z z' : F.obj G.ring} (g : z ⟶ z')
      (m : F.obj G.right₀) :
      (F.app (L.second ≫ G.right) ⋙ G.bothValue B).map (((L.fourRings P₀ m).obj z₁).map g) ≫
          (L.outTwiceIso B P₀ z₁ z' m).hom =
        (L.outTwiceIso B P₀ z₁ z m).hom ≫
          (B.map ((G.actOut.obj ((G.actOut.obj P₀).obj z₁)).map g)).app m := by
    refine Eq.trans ?_ ((L.outTwiceIso_natural B (P₀ := P₀) (m := m) (𝟙 z₁) g).trans ?_)
    · rfl
    · simp
  inNatural₁ (P₀ : F.obj G.left₀) {z z' : F.obj G.ring} (g : z ⟶ z') (z₂ : F.obj G.ring)
      (m : F.obj G.right₀) :
      (F.app (L.first ≫ G.left) ⋙ G.bothValue B).map (((L.fourRings P₀ m).flip.obj z₂).map g) ≫
          (L.inTwiceIso B P₀ z' z₂ m).hom =
        (L.inTwiceIso B P₀ z z₂ m).hom ≫
          (B.obj P₀).map ((G.actIn.obj ((G.actIn.obj m).obj z₂)).map g) := by
    refine Eq.trans ?_ ((L.inTwiceIso_natural B (P₀ := P₀) (m := m) g (𝟙 z₂)).trans ?_)
    · rfl
    · simp
  outNatural₁ (P₀ : F.obj G.left₀) {z z' : F.obj G.ring} (g : z ⟶ z') (z₂ : F.obj G.ring)
      (m : F.obj G.right₀) :
      (F.app (L.second ≫ G.right) ⋙ G.bothValue B).map (((L.fourRings P₀ m).flip.obj z₂).map g) ≫
          (L.outTwiceIso B P₀ z' z₂ m).hom =
        (L.outTwiceIso B P₀ z z₂ m).hom ≫
          (B.map ((G.actOut.map ((G.actOut.obj P₀).map g)).app z₂)).app m := by
    refine Eq.trans ?_ ((L.outTwiceIso_natural B (P₀ := P₀) (m := m) g (𝟙 z₂)).trans ?_)
    · rfl
    · simp

end RingLayers

end FactorizationHomology.Bridge.DiskFunctor

end

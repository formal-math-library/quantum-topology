/-
The identification on an overlap with a middle member, from a shift of that member.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.ElementPairs

/-!
# The identification on an overlap

An object `three` has three picks, to a base, a ring and a marked object, and two morphisms to an
object of pairs: one glues the ring to the marked object, the other to the base.  A natural
isomorphism which shifts the ring from the second to the first argument of a bifunctor then
identifies the two composites with that bifunctor, whatever objects the picks are compared with.

* `DiskFunctor.RingOverlap`: the objects and morphisms.
* `RingOverlap.intoRing`, `outRing`: the ring attached to either argument.
* `RingOverlap.shiftAt`: the identification at an element with given picks; `shiftAt_natural`,
  from `leftPicks_natural` and `rightPicks_natural`.
* `RingOverlap.theta`: the natural isomorphism; `theta_hom_app`.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor

universe v u vC uC vE uE

open Elements

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} (F : DiskFunctor.{v, u} hC P)

namespace Elements

variable {F}

/-- The morphism of an object to its image. -/
abbrev carry {X Y : {D : C // P D}} (f : X.1 ⟶ Y.1) (x : F.obj X) :
    (⟨X, x⟩ : F.Elements) ⟶ ⟨Y, (F.app f).obj x⟩ :=
  ⟨f, 𝟙 _⟩

theorem carry_natural {X Y : {D : C // P D}} (f : X.1 ⟶ Y.1) {x x' : F.obj X} (a : x ⟶ x') :
    carry f x ≫ lift ((F.app f).map a) = lift a ≫ carry f x' :=
  (comp_lift _ _).trans ((congrArg (Hom.mk (X := ⟨X, x⟩) (Y := ⟨Y, (F.app f).obj x'⟩) f)
    ((Category.id_comp _).trans (Category.comp_id _).symm)).trans (lift_comp a (carry f x')).symm)

/-- Two carried morphisms are natural. -/
theorem carry_carry_natural {X Y Z : {D : C // P D}} (p : Y.1 ⟶ Z.1) (f : X.1 ⟶ Y.1)
    {x x' : F.obj X} (a : x ⟶ x') :
    (carry f x ≫ carry p _) ≫ lift ((F.app p).map ((F.app f).map a)) =
      lift a ≫ carry f x' ≫ carry p _ := by
  rw [Category.assoc, carry_natural, ← Category.assoc, carry_natural, Category.assoc]

variable {W W' : F.Elements} {X : {D : C // P D}} {a b : F.obj X}

/-- The comparison of two morphisms over one morphism. -/
abbrev baseCompare (n : W ⟶ ⟨X, a⟩) (n' : W ⟶ ⟨X, b⟩) [IsIso (Hom.fibre (Y := ⟨X, a⟩) n)]
    [IsIso (Hom.fibre (Y := ⟨X, b⟩) n')]
    (h : Hom.base (Y := ⟨X, b⟩) n' = Hom.base (Y := ⟨X, a⟩) n) : a ≅ b :=
  pathCompare n n' ((Path.refl _).cast rfl h)

theorem baseCompare_natural {a' b' : F.obj X} (l : W ⟶ W') {n : W ⟶ ⟨X, a⟩} {n' : W ⟶ ⟨X, b⟩}
    [IsIso (Hom.fibre (Y := ⟨X, a⟩) n)] [IsIso (Hom.fibre (Y := ⟨X, b⟩) n')]
    {m : W' ⟶ ⟨X, a'⟩} {m' : W' ⟶ ⟨X, b'⟩} [IsIso (Hom.fibre (Y := ⟨X, a'⟩) m)]
    [IsIso (Hom.fibre (Y := ⟨X, b'⟩) m')]
    (h : Hom.base (Y := ⟨X, b⟩) n' = Hom.base (Y := ⟨X, a⟩) n)
    (h' : Hom.base (Y := ⟨X, b'⟩) m' = Hom.base (Y := ⟨X, a'⟩) m) {f : a ⟶ a'} {g : b ⟶ b'}
    (hf : n ≫ lift f = l ≫ m) (hg : n' ≫ lift g = l ≫ m') :
    f ≫ (baseCompare m m' h').hom = (baseCompare n n' h).hom ≫ g :=
  (pathCompare_natural l _ _ hf hg fun _ =>
    (Category.comp_id _).symm.trans (congrArg Hom.base hf)).symm

end Elements

/-- Two morphisms to the parts of a pair, followed by a morphism of the pair, are natural. -/
theorem Pairing.toPair_toAlong_natural {F : DiskFunctor.{v, u} hC P} {X Y Z V : {D : C // P D}}
    (π : F.Pairing X Y Z) (h : Z.1 ⟶ V.1) {U U' : F.Elements} (α : U ⟶ U') {x x' : F.obj X}
    {y y' : F.obj Y} {c₁ : U ⟶ ⟨X, x⟩} {c₂ : U ⟶ ⟨Y, y⟩} {c₁' : U' ⟶ ⟨X, x'⟩} {c₂' : U' ⟶ ⟨Y, y'⟩}
    {k : U.base.1 ⟶ Z.1} {k' : U'.base.1 ⟶ Z.1} (h₁ h₂ h₁' h₂') (hk : k = Hom.base α ≫ k')
    {f : x ⟶ x'} {g : y ⟶ y'} (hf : c₁ ≫ lift f = α ≫ c₁') (hg : c₂ ≫ lift g = α ≫ c₂') :
    (π.toPair x y c₁ c₂ k h₁ h₂ ≫ π.toAlong x y h) ≫
        lift (((π.along h).map f).app y ≫ ((π.along h).obj x').map g) =
      α ≫ π.toPair x' y' c₁' c₂' k' h₁' h₂' ≫ π.toAlong x' y' h := by
  subst hk
  rw [← π.map_value_eq, Category.assoc, ← π.liftMap_toAlong, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) ((π.isPairing x' y').hom_ext ?_ ?_)
  · rw [Category.assoc, Category.assoc, π.liftMap_proj₁, π.toPair_proj₁_assoc,
      π.toPair_proj₁, hf]
  · rw [Category.assoc, Category.assoc, π.liftMap_proj₂, π.toPair_proj₂_assoc,
      π.toPair_proj₂, hg]

/-- An object with three picks and two morphisms to an object of pairs, which glue the middle
pick to one or the other. -/
structure RingOverlap where
  /-- The base. -/
  left₀ : {D : C // P D}
  /-- The ring. -/
  ring : {D : C // P D}
  /-- The marked object. -/
  right₀ : {D : C // P D}
  /-- The base beside the ring. -/
  besideOut : {D : C // P D}
  /-- The marked object beside the ring. -/
  besideIn : {D : C // P D}
  /-- The base beside the ring is their pair. -/
  pairOut : F.Pairing left₀ ring besideOut
  /-- The marked object beside the ring is their pair. -/
  pairIn : F.Pairing right₀ ring besideIn
  /-- The ring glued to the base. -/
  attachOut : besideOut.1 ⟶ left₀.1
  /-- The ring glued to the marked object. -/
  attachIn : besideIn.1 ⟶ right₀.1
  /-- The model. -/
  both : {D : C // P D}
  /-- Its first pick. -/
  fst : both.1 ⟶ left₀.1
  /-- Its second pick. -/
  snd : both.1 ⟶ right₀.1
  /-- The overlap. -/
  three : {D : C // P D}
  /-- The first pick of the overlap. -/
  pickLeft : three.1 ⟶ left₀.1
  /-- The middle pick. -/
  pickRing : three.1 ⟶ ring.1
  /-- The last pick. -/
  pickRight : three.1 ⟶ right₀.1
  /-- The picks of the base and the ring. -/
  toOut : three.1 ⟶ besideOut.1
  /-- The picks of the marked object and the ring. -/
  toIn : three.1 ⟶ besideIn.1
  toOut_fst : toOut ≫ pairOut.fst = pickLeft
  toOut_snd : toOut ≫ pairOut.snd = pickRing
  toIn_fst : toIn ≫ pairIn.fst = pickRight
  toIn_snd : toIn ≫ pairIn.snd = pickRing
  /-- The ring glued to the marked object. -/
  left : three.1 ⟶ both.1
  /-- The ring glued to the base. -/
  right : three.1 ⟶ both.1
  left_fst : left ≫ fst = pickLeft
  left_snd : left ≫ snd = toIn ≫ attachIn
  right_fst : right ≫ fst = toOut ≫ attachOut
  right_snd : right ≫ snd = pickRight

namespace RingOverlap

variable {F} (G : RingOverlap F) {T : Type uE} [Category.{vE} T]
  (B : F.obj G.left₀ ⥤ F.obj G.right₀ ⥤ T)

/-- The ring glued to the first argument, as a functor of the two arguments. -/
abbrev actOut : F.obj G.left₀ ⥤ F.obj G.ring ⥤ F.obj G.left₀ :=
  G.pairOut.along G.attachOut

/-- The ring glued to the second argument. -/
abbrev actIn : F.obj G.right₀ ⥤ F.obj G.ring ⥤ F.obj G.right₀ :=
  G.pairIn.along G.attachIn

/-- The ring attached to the second argument of the bifunctor. -/
@[simps]
def intoRing : F.obj G.left₀ × F.obj G.right₀ ⥤ F.obj G.ring ⥤ T where
  obj p := G.actIn.obj p.2 ⋙ B.obj p.1
  map f := G.actIn.map f.2 ◫ B.map f.1

/-- The ring attached to the first argument of the bifunctor. -/
@[simps]
def outRing : F.obj G.left₀ × F.obj G.right₀ ⥤ F.obj G.ring ⥤ T where
  obj p := G.actOut.obj p.1 ⋙ B.flip.obj p.2
  map f := G.actOut.map f.1 ◫ B.flip.map f.2

/-- The bifunctor at a model. -/
abbrev bothValue : F.obj G.both ⥤ T :=
  (F.app G.fst).prod' (F.app G.snd) ⋙ Functor.uncurry.obj B

variable (Θ : G.intoRing B ≅ G.outRing B)

section At

variable (o : F.obj G.three) {P₀ : F.obj G.left₀} {z : F.obj G.ring} {m : F.obj G.right₀}
  (n₀ : (⟨G.three, o⟩ : F.Elements) ⟶ ⟨G.left₀, P₀⟩)
  (nR : (⟨G.three, o⟩ : F.Elements) ⟶ ⟨G.ring, z⟩)
  (nM : (⟨G.three, o⟩ : F.Elements) ⟶ ⟨G.right₀, m⟩) [IsIso (Hom.fibre n₀)] [IsIso (Hom.fibre nR)]
  [IsIso (Hom.fibre nM)] (h₀ : Hom.base n₀ = G.pickLeft) (hR : Hom.base nR = G.pickRing)
  (hM : Hom.base nM = G.pickRight)

/-- The ring and the base, glued. -/
abbrev gluedOut : (⟨G.three, o⟩ : F.Elements) ⟶ ⟨G.left₀, (G.actOut.obj P₀).obj z⟩ :=
  G.pairOut.toPair P₀ z n₀ nR G.toOut (G.toOut_fst.trans h₀.symm) (G.toOut_snd.trans hR.symm) ≫
    G.pairOut.toAlong P₀ z G.attachOut

/-- The ring and the marked object, glued. -/
abbrev gluedIn : (⟨G.three, o⟩ : F.Elements) ⟶ ⟨G.right₀, (G.actIn.obj m).obj z⟩ :=
  G.pairIn.toPair m z nM nR G.toIn (G.toIn_fst.trans hM.symm) (G.toIn_snd.trans hR.symm) ≫
    G.pairIn.toAlong m z G.attachIn

/-- The picks of the first composite. -/
def leftPicks : ((F.app G.fst).prod' (F.app G.snd)).obj ((F.app G.left).obj o) ≅
    (P₀, (G.actIn.obj m).obj z) :=
  Iso.prod (baseCompare (carry G.left o ≫ carry G.fst _) n₀ (h₀.trans G.left_fst.symm))
    (baseCompare (carry G.left o ≫ carry G.snd _) (G.gluedIn o nR nM hR hM) G.left_snd.symm)

/-- The picks of the second composite. -/
def rightPicks : ((F.app G.fst).prod' (F.app G.snd)).obj ((F.app G.right).obj o) ≅
    ((G.actOut.obj P₀).obj z, m) :=
  Iso.prod (baseCompare (carry G.right o ≫ carry G.fst _) (G.gluedOut o n₀ nR h₀ hR)
      G.right_fst.symm)
    (baseCompare (carry G.right o ≫ carry G.snd _) nM (hM.trans G.right_snd.symm))

/-- **The identification at an element with given picks.** -/
def shiftAt : (G.bothValue B).obj ((F.app G.left).obj o) ≅
    (G.bothValue B).obj ((F.app G.right).obj o) :=
  (Functor.uncurry.obj B).mapIso (G.leftPicks o n₀ nR nM h₀ hR hM) ≪≫
    (Θ.app (P₀, m)).app z ≪≫
      ((Functor.uncurry.obj B).mapIso (G.rightPicks o n₀ nR nM h₀ hR hM)).symm

end At

variable {o o' : F.obj G.three} (a : o ⟶ o')
  {P₀ P₀' : F.obj G.left₀} {z z' : F.obj G.ring} {m m' : F.obj G.right₀}
  {n₀ : (⟨G.three, o⟩ : F.Elements) ⟶ ⟨G.left₀, P₀⟩}
  {nR : (⟨G.three, o⟩ : F.Elements) ⟶ ⟨G.ring, z⟩}
  {nM : (⟨G.three, o⟩ : F.Elements) ⟶ ⟨G.right₀, m⟩}
  {n₀' : (⟨G.three, o'⟩ : F.Elements) ⟶ ⟨G.left₀, P₀'⟩}
  {nR' : (⟨G.three, o'⟩ : F.Elements) ⟶ ⟨G.ring, z'⟩}
  {nM' : (⟨G.three, o'⟩ : F.Elements) ⟶ ⟨G.right₀, m'⟩}
  [IsIso (Hom.fibre n₀)] [IsIso (Hom.fibre nR)] [IsIso (Hom.fibre nM)]
  [IsIso (Hom.fibre n₀')] [IsIso (Hom.fibre nR')] [IsIso (Hom.fibre nM')]
  (h₀ : Hom.base n₀ = G.pickLeft) (hR : Hom.base nR = G.pickRing)
  (hM : Hom.base nM = G.pickRight) (h₀' : Hom.base n₀' = G.pickLeft)
  (hR' : Hom.base nR' = G.pickRing) (hM' : Hom.base nM' = G.pickRight)
  {f : P₀ ⟶ P₀'} {g : z ⟶ z'} {l : m ⟶ m'}
  (hf : n₀ ≫ lift f = lift a ≫ n₀') (hg : nR ≫ lift g = lift a ≫ nR')
  (hl : nM ≫ lift l = lift a ≫ nM')

include hf hg hl in
/-- The picks of the first composite are natural in the element and its picks. -/
theorem leftPicks_natural :
    ((F.app G.fst).prod' (F.app G.snd)).map ((F.app G.left).map a) ≫
        (G.leftPicks o' n₀' nR' nM' h₀' hR' hM').hom =
      (G.leftPicks o n₀ nR nM h₀ hR hM).hom ≫
        (show (P₀, (G.actIn.obj m).obj z) ⟶ (P₀', (G.actIn.obj m').obj z') from
          (f, (G.actIn.map l).app z ≫ (G.actIn.obj m').map g)) :=
  Prod.ext (baseCompare_natural (lift a) _ _ (carry_carry_natural G.fst G.left a) hf)
    (baseCompare_natural (lift a) _ _ (carry_carry_natural G.snd G.left a)
      (G.pairIn.toPair_toAlong_natural G.attachIn (lift a) _ _ _ _ (Category.id_comp _).symm hl hg))

include hf hg hl in
/-- The picks of the second composite are natural in the element and its picks. -/
theorem rightPicks_natural :
    ((F.app G.fst).prod' (F.app G.snd)).map ((F.app G.right).map a) ≫
        (G.rightPicks o' n₀' nR' nM' h₀' hR' hM').hom =
      (G.rightPicks o n₀ nR nM h₀ hR hM).hom ≫
        (show ((G.actOut.obj P₀).obj z, m) ⟶ ((G.actOut.obj P₀').obj z', m') from
          ((G.actOut.map f).app z ≫ (G.actOut.obj P₀').map g, l)) :=
  Prod.ext (baseCompare_natural (lift a) _ _ (carry_carry_natural G.fst G.right a)
      (G.pairOut.toPair_toAlong_natural G.attachOut (lift a) _ _ _ _ (Category.id_comp _).symm
        hf hg))
    (baseCompare_natural (lift a) _ _ (carry_carry_natural G.snd G.right a) hl)

include hf hg hl in
/-- The identifications are natural in the element and its picks. -/
theorem shiftAt_natural :
    (G.bothValue B).map ((F.app G.left).map a) ≫
        (G.shiftAt B Θ o' n₀' nR' nM' h₀' hR' hM').hom =
      (G.shiftAt B Θ o n₀ nR nM h₀ hR hM).hom ≫ (G.bothValue B).map ((F.app G.right).map a) := by
  let μ : (P₀, (G.actIn.obj m).obj z) ⟶ (P₀', (G.actIn.obj m').obj z') :=
    (f, (G.actIn.map l).app z ≫ (G.actIn.obj m').map g)
  let ν : ((G.actOut.obj P₀).obj z, m) ⟶ ((G.actOut.obj P₀').obj z', m') :=
    ((G.actOut.map f).app z ≫ (G.actOut.obj P₀').map g, l)
  have e₁ := G.leftPicks_natural a h₀ hR hM h₀' hR' hM' hf hg hl
  have e₂ := G.rightPicks_natural a h₀ hR hM h₀' hR' hM' hf hg hl
  have e₃ : (Functor.uncurry.obj B).map μ ≫ (Θ.app (P₀', m')).hom.app z' =
      (Θ.app (P₀, m)).hom.app z ≫ (Functor.uncurry.obj B).map ν :=
    middle f g l
  refine chain (U := Functor.uncurry.obj B) e₁ e₂ e₃
where
  middle {P₀ P₀' : F.obj G.left₀} {z z' : F.obj G.ring} {m m' : F.obj G.right₀} (f : P₀ ⟶ P₀')
      (g : z ⟶ z') (l : m ⟶ m') :
      (Functor.uncurry.obj B).map
          (show (P₀, (G.actIn.obj m).obj z) ⟶ (P₀', (G.actIn.obj m').obj z') from
            (f, (G.actIn.map l).app z ≫ (G.actIn.obj m').map g)) ≫ (Θ.app (P₀', m')).hom.app z' =
        (Θ.app (P₀, m)).hom.app z ≫ (Functor.uncurry.obj B).map
          (show ((G.actOut.obj P₀).obj z, m) ⟶ ((G.actOut.obj P₀').obj z', m') from
            ((G.actOut.map f).app z ≫ (G.actOut.obj P₀').map g, l)) := by
    have h := congr_app (Θ.hom.naturality (show (P₀, m) ⟶ (P₀', m') from (f, l))) z
    exact middleChain B h ((Θ.hom.app (P₀', m')).naturality g)
  middleChain {X : Type u} [Category.{v} X] {Y : Type u} [Category.{v} Y] (B : X ⥤ Y ⥤ T)
      {P P' R R' R'' : X}
      {M M' M'' N N' : Y} {f : P ⟶ P'} {l₁ : M ⟶ M'} {l₂ : M' ⟶ M''} {r₁ : R ⟶ R'} {r₂ : R' ⟶ R''}
      {n : N ⟶ N'} {θ : (B.obj P).obj M ⟶ (B.obj R).obj N}
      {θ₁ : (B.obj P').obj M' ⟶ (B.obj R').obj N'} {θ₂ : (B.obj P').obj M'' ⟶ (B.obj R'').obj N'}
      (h : ((B.map f).app M ≫ (B.obj P').map l₁) ≫ θ₁ =
        θ ≫ (B.obj R).map n ≫ (B.map r₁).app N')
      (hz : (B.obj P').map l₂ ≫ θ₂ = θ₁ ≫ (B.map r₂).app N') :
      (Functor.uncurry.obj B).map (show (P, M) ⟶ (P', M'') from (f, l₁ ≫ l₂)) ≫ θ₂ =
        θ ≫ (Functor.uncurry.obj B).map (show (R, N) ⟶ (R'', N') from (r₁ ≫ r₂, n)) := by
    simp only [Functor.uncurry_obj_map, Functor.map_comp, NatTrans.comp_app, Category.assoc] at h ⊢
    rw [hz, reassoc_of% h]
    simp
  chain {D : Type u} [Category.{v} D] {U : D ⥤ T} {x₁ x₂ x₃ x₄ p₁ p₂ p₃ p₄ : D} {α : x₁ ⟶ x₂}
      {L' : x₂ ≅ p₂} {L : x₁ ≅ p₁} {μ : p₁ ⟶ p₂} {β : x₃ ⟶ x₄} {R' : x₄ ≅ p₄} {R : x₃ ≅ p₃}
      {ν : p₃ ⟶ p₄} {t : U.obj p₁ ⟶ U.obj p₃} {t' : U.obj p₂ ⟶ U.obj p₄}
      (e₁ : α ≫ L'.hom = L.hom ≫ μ) (e₂ : β ≫ R'.hom = R.hom ≫ ν)
      (e₃ : U.map μ ≫ t' = t ≫ U.map ν) :
      U.map α ≫ U.map L'.hom ≫ t' ≫ U.map R'.inv =
        (U.map L.hom ≫ t ≫ U.map R.inv) ≫ U.map β := by
    rw [← Functor.map_comp_assoc, e₁, Functor.map_comp_assoc, reassoc_of% e₃]
    simp only [Category.assoc, ← Functor.map_comp]
    rw [← Category.comp_id (R.inv ≫ β), ← R'.hom_inv_id, Category.assoc, reassoc_of% e₂,
      Iso.inv_hom_id_assoc]

/-- **The identification on the overlap.** -/
def theta : F.app G.left ⋙ G.bothValue B ≅ F.app G.right ⋙ G.bothValue B :=
  NatIso.ofComponents
    (fun o => G.shiftAt B Θ o (carry G.pickLeft o) (carry G.pickRing o) (carry G.pickRight o) rfl
      rfl rfl)
    fun a => G.shiftAt_natural B Θ a rfl rfl rfl rfl rfl rfl (carry_natural _ a)
      (carry_natural _ a) (carry_natural _ a)

theorem theta_hom_app {o : F.obj G.three} {P₀ : F.obj G.left₀} {z : F.obj G.ring}
    {m : F.obj G.right₀} {n₀ : (⟨G.three, o⟩ : F.Elements) ⟶ ⟨G.left₀, P₀⟩}
    {nR : (⟨G.three, o⟩ : F.Elements) ⟶ ⟨G.ring, z⟩}
    {nM : (⟨G.three, o⟩ : F.Elements) ⟶ ⟨G.right₀, m⟩} [IsIso (Hom.fibre n₀)]
    [IsIso (Hom.fibre nR)] [IsIso (Hom.fibre nM)] (h₀ : Hom.base n₀ = G.pickLeft)
    (hR : Hom.base nR = G.pickRing) (hM : Hom.base nM = G.pickRight) :
    (G.theta B Θ).hom.app o = (G.shiftAt B Θ o n₀ nR nM h₀ hR hM).hom := by
  obtain ⟨f, hf, -⟩ := existsUnique_comp_lift (carry G.pickLeft o) n₀ h₀
  obtain ⟨g, hg, -⟩ := existsUnique_comp_lift (carry G.pickRing o) nR hR
  obtain ⟨l, hl, -⟩ := existsUnique_comp_lift (carry G.pickRight o) nM hM
  have h := G.shiftAt_natural B Θ (𝟙 o) (n₀ := carry G.pickLeft o) (nR := carry G.pickRing o)
    (nM := carry G.pickRight o) rfl rfl rfl h₀ hR hM
    (f := f) (g := g) (l := l) (by rw [hf, lift_id]; exact (Category.id_comp _).symm)
    (by rw [hg, lift_id]; exact (Category.id_comp _).symm)
    (by rw [hl, lift_id]; exact (Category.id_comp _).symm)
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at h
  exact h.symm

end RingOverlap

end FactorizationHomology.Bridge.DiskFunctor

end

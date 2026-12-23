import Canon.AlgebraicTopology.Spectrum.Diagram.AbsoluteStable.Generating.KMapSpace

universe u

open CategoryTheory PointedTop KTop KTopStar MonoidalCategory Topology

noncomputable section

namespace KTopStar

/-- Two points of `F_*(A, C)` with the same underlying function are equal.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7), the based function space `F_*(A, C)`.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem fstarK_ext {A C : Obj.{u}} {v w : FStarK A C}
    (h : ∀ a, fn (fromK v).1 a = fn (fromK w).1 a) : v = w :=
  (WithGeneratedByTopology.equiv (X := KTest.{u})).injective (Subtype.ext (map_ext h))

/-- The inclusion `F_*(A, C) → Map(A, C)` of the based maps among all maps, a map of k-spaces.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7), the based function space `F_*(A, C)`.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def fstarIncl (A C : Obj.{u}) : FStarK A C ⟶ Map A.right C.right :=
  KTop.mk (fun v => (fromK v).1)
    (continuous_subtype_val.comp WithGeneratedByTopology.continuous_equiv)

/-- A map of k-spaces `h : T → Map(A, C)` whose values keep the basepoint, as a map into
`F_*(A, C)`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7), the based function space `F_*(A, C)`.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def toFStarK {T : KTop.{u}} {A C : Obj.{u}} (h : T ⟶ Map A.right C.right)
    (hb : ∀ t, fn (ap h t) (base A) = base C) : T ⟶ FStarK A C :=
  KTop.mk (fun t => toK (⟨ap h t, hb t⟩ : {v : Map A.right C.right // fn v (base A) = base C}))
    (continuous_toK_comp _ (h.hom.hom.continuous.subtype_mk _))

/-- From a map of k-spaces `g : T → Map(A ∧ B, C)`, the map `B ⊗ T → Map(A, C)`,
`(b, t) ↦ (a ↦ g t [a, b])`: kTop's `curryK` of `A ⊗ (B ⊗ T) → (A ∧ B) ⊗ Map(A ∧ B, C) → C`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7), currying maps out of a smash product.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def smashCurryK {T : KTop.{u}} {A B C : Obj.{u}} (g : T ⟶ Map (smashK A B) C.right) :
    B.right ⊗ T ⟶ Map A.right C.right :=
  curryK (plift (plift (pfst _ _) (psnd _ _ ≫ pfst _ _) ≫ smashQuot A B)
    (psnd _ _ ≫ psnd _ _ ≫ g) ≫ uncurryK (𝟙 (Map (smashK A B) C.right)))

/-- `smashCurryK g` sends `(b, t)` to `a ↦ g t [a, b]`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem smashCurryK_apply {T : KTop.{u}} {A B C : Obj.{u}} (g : T ⟶ Map (smashK A B) C.right)
    (z : (B.right ⊗ T : KTop.{u})) (a : A.right) :
    fn (ap (smashCurryK g) z) a = fn (ap g (fromP z).2) (smk a (fromP z).1) := rfl

/-- The function `(A ∧ B) ⊗ T → C`, `([a, b], t) ↦ g (b, t) a`, of a map `g : B ⊗ T → Map(A, C)`
whose values vanish at `a₀` and at `b₀`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def smashUncurryFun {T : KTop.{u}} {A B C : Obj.{u}} (g : B.right ⊗ T ⟶ Map A.right C.right)
    (hl : ∀ b t, fn (ap g (ofP b t)) (base A) = base C)
    (hr : ∀ a t, fn (ap g (ofP (base B) t)) a = base C) : Pr (smashK A B) T → C.right :=
  fun z => smashLift (fun a b => fn (ap g (ofP b (fromP z).2)) a) (base C)
    (fun b => hl b _) (fun a => hr a _) (fromP z).1

/-- `smashUncurryFun` is continuous on the k-product: its composite with the quotient
`k(A × B) ⊗ T → (A ∧ B) ⊗ T` is a composite of maps of k-spaces, and the k-product with `T`
keeps the quotient (`tensorQuotLeft`).

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem continuous_smashUncurryFun {T : KTop.{u}} {A B C : Obj.{u}}
    (g : B.right ⊗ T ⟶ Map A.right C.right)
    (hl : ∀ b t, fn (ap g (ofP b t)) (base A) = base C)
    (hr : ∀ a t, fn (ap g (ofP (base B) t)) a = base C) :
    Continuous (smashUncurryFun g hl hr) := by
  refine tensorQuotLeft (Pr A.right B.right) T C.right (wedgeRel A B) _ ?_
  let φ : Pr (Pr A.right B.right) T ⟶ C.right :=
    plift (pfst _ _ ≫ pfst _ _) (plift (pfst _ _ ≫ psnd _ _) (psnd _ _) ≫ g) ≫
      uncurryK (𝟙 (Map A.right C.right))
  exact φ.hom.hom.continuous.congr fun _ => rfl

/-- From a map `g : B ⊗ T → Map(A, C)` vanishing at `a₀` and `b₀`, the map of k-spaces
`T → Map(A ∧ B, C)`, `t ↦ ([a, b] ↦ g (b, t) a)`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def smashUncurryK {T : KTop.{u}} {A B C : Obj.{u}} (g : B.right ⊗ T ⟶ Map A.right C.right)
    (hl : ∀ b t, fn (ap g (ofP b t)) (base A) = base C)
    (hr : ∀ a t, fn (ap g (ofP (base B) t)) a = base C) : T ⟶ Map (smashK A B) C.right :=
  curryK (A := smashK A B) (B := T)
    (KTop.mk (smashUncurryFun g hl hr) (continuous_smashUncurryFun g hl hr))

/-- `smashUncurryK g` sends `t` to `[a, b] ↦ g (b, t) a`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem smashUncurryK_apply {T : KTop.{u}} {A B C : Obj.{u}}
    (g : B.right ⊗ T ⟶ Map A.right C.right)
    (hl : ∀ b t, fn (ap g (ofP b t)) (base A) = base C)
    (hr : ∀ a t, fn (ap g (ofP (base B) t)) a = base C) (t : T) (a : A.right) (b : B.right) :
    fn (ap (smashUncurryK g hl hr) t) (smk a b) = fn (ap g (ofP b t)) a := rfl

/-- The curried map `F_*(A ∧ B, C) → F_*(B, F_*(A, C))`, `v ↦ (b ↦ (a ↦ v [a, b]))`, a map of
k-spaces.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7), where the smash product and based function spaces are related by adjunction.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def expCurry (A B C : Obj.{u}) : FStarK (smash A B) C ⟶ FStarK B (FStar A C) :=
  toFStarK (A := B) (C := FStar A C)
    (curryK (toFStarK (A := A) (C := C) (smashCurryK (fstarIncl (smash A B) C)) fun z =>
      (congrArg (fun q => fn (fromK (fromP z).2).1 q) (smk_base_left (fromP z).1)).trans
        (fromK (fromP z).2).2))
    fun v => fstarK_ext fun a =>
      (congrArg (fun q => fn (fromK v).1 q) (smk_base_right a)).trans (fromK v).2

/-- The uncurried map `F_*(B, F_*(A, C)) → F_*(A ∧ B, C)`, `w ↦ ([a, b] ↦ w b a)`, a map of
k-spaces.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7), where the smash product and based function spaces are related by adjunction.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def expUncurry (A B C : Obj.{u}) : FStarK B (FStar A C) ⟶ FStarK (smash A B) C :=
  toFStarK (A := smash A B) (C := C)
    (smashUncurryK (uncurryK (fstarIncl B (FStar A C)) ≫ fstarIncl A C)
      (fun b w => (fromK (fn (fromK w).1 b)).2)
      (fun a w => congrArg (fun p : (FStar A C).right => fn (fromK p).1 a) (fromK w).2))
    fun w => (fromK (fn (fromK w).1 (base B))).2

/-- The enriched pointed exponential law in based k-spaces: `F_*(A ∧ B, C) ≅ F_*(B, F_*(A, C))`
as based k-spaces (a based homeomorphism), `v ↦ (b ↦ (a ↦ v [a, b]))`, inverse
`w ↦ ([a, b] ↦ w b a)`. Both maps are composites of kTop's exponential law; they are mutually
inverse on points.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7), where the smash product and based function spaces are related by adjunction.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def expLawIso (A B C : Obj.{u}) : FStar (smash A B) C ≅ FStar B (FStar A C) :=
  bIso (ap (expCurry A B C)) (ap (expUncurry A B C)) (expCurry A B C).hom.hom.continuous
    (expUncurry A B C).hom.hom.continuous (fstarK_ext fun _ => fstarK_ext fun _ => rfl)
    (fun _ => fstarK_ext fun q => smash_ind (fun _ _ => rfl) q)
    (fun _ => fstarK_ext fun _ => fstarK_ext fun _ => rfl)

/-- `expLawIso` on points: the image of `v` sends `b` to `a ↦ v [a, b]`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7), where the exponential law for based k-spaces is used; here it holds by `rfl`.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem expLawIso_hom_apply {A B C : Obj.{u}} (v : FStarK (smash A B) C) (b : B.right)
    (a : A.right) :
    fn (fromK (fn (fromK (ap (expLawIso A B C).hom.right v)).1 b)).1 a = fn (fromK v).1 (smk a b) :=
  rfl

end KTopStar

namespace WSpace

namespace KWSpace

/-- Two points of `DT(X, Y)` with the same maps at every object of the small skeleton are equal.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
pp. 7–8, pdf pp. 7–8), where the space of natural transformations `DT(X, Y)` is described.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem dtSet_ext {X Y : KWSpace} {f g : DTSet X Y}
    (h : ∀ d x, ap (f.nat.app d).right x = ap (g.nat.app d).right x) : f = g := by
  cases f
  cases g
  congr 1
  exact NatTrans.ext (funext fun d => Under.UnderMorphism.ext (hom_ext' (h d)))

/-- The `d`-th coordinate `DT(X, Y) → Map(X(d), Y(d))`, `f ↦ f_d`, a map of k-spaces (the
subspace topology of the product, k-ified).

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
pp. 7–8, pdf pp. 7–8), where `DT(X, Y)` is topologized as a subspace of a product of mapping
spaces.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def dtCoord (X Y : KWSpace) (d : SkW) :
    (DT X Y).right ⟶
      Map (X.toFunctor.obj (skInc.obj d)).right (Y.toFunctor.obj (skInc.obj d)).right :=
  KTop.mk (fun f => (dtComp (fromK (T := DTSet X Y) f) d).1)
    (continuous_subtype_val.comp ((continuous_apply d).comp
      ((continuous_induced_dom (f := fun (f : DTSet X Y) d => dtComp f d)).comp
        WithGeneratedByTopology.continuous_equiv)))

/-- The point of `DT(X, Y)` at `t` of a family of maps `h_d : T → Map(X(d), Y(d))` over the small
skeleton whose values keep the basepoint and on which `µ̃` and `ν̃` agree.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
pp. 7–8, pdf pp. 7–8), where `DT(X, Y)` is described as an equalizer of the maps `µ̃` and `ν̃`.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def dtPoint {X Y : KWSpace} {T : KTop.{0}}
    (h : ∀ d : SkW,
      T ⟶ Map (X.toFunctor.obj (skInc.obj d)).right (Y.toFunctor.obj (skInc.obj d)).right)
    (hb : ∀ d t, fn (ap (h d) t) (KTopStar.base _) = KTopStar.base _)
    (hn : ∀ {d d' : SkW} (α : d ⟶ d') t (x : (X.toFunctor.obj (skInc.obj d)).right),
      ap (Y.toFunctor.map (skInc.map α)).right (fn (ap (h d) t) x) =
        fn (ap (h d') t) (ap (X.toFunctor.map (skInc.map α)).right x))
    (t : T) : DTSet X Y :=
  ⟨{ app := fun d => bmk (fun x => fn (ap (h d) t) x)
        ((IsGeneratedBy.continuous_iff (X := KTest.{0}) _).2 (fn (ap (h d) t)).prop) (hb d t)
     naturality := fun _ _ α => Under.UnderMorphism.ext (hom_ext' fun x => (hn α t x).symm) }⟩

/-- A family as in `dtPoint` gives a map of k-spaces `T → DT(X, Y)`: into the equalizer, each
coordinate is continuous.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
pp. 7–8, pdf pp. 7–8), where `DT(X, Y)` is described as an equalizer of the maps `µ̃` and `ν̃`.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def dtLift {X Y : KWSpace} {T : KTop.{0}}
    (h : ∀ d : SkW,
      T ⟶ Map (X.toFunctor.obj (skInc.obj d)).right (Y.toFunctor.obj (skInc.obj d)).right)
    (hb : ∀ d t, fn (ap (h d) t) (KTopStar.base _) = KTopStar.base _)
    (hn : ∀ {d d' : SkW} (α : d ⟶ d') t (x : (X.toFunctor.obj (skInc.obj d)).right),
      ap (Y.toFunctor.map (skInc.map α)).right (fn (ap (h d) t) x) =
        fn (ap (h d') t) (ap (X.toFunctor.map (skInc.map α)).right x)) :
    T ⟶ (DT X Y).right :=
  KTop.mk (fun t => toK (dtPoint h hb hn t))
    (continuous_toK_comp (A := T) (T := DTSet X Y) _ (continuous_induced_rng.2
      (continuous_pi fun d => ((h d).hom.hom.continuous.subtype_mk (hb d)).congr fun _ =>
        Subtype.ext (map_ext fun _ => rfl))))

/-- The forward map of (1.2) enriched, `DT(X ∧ B, Y) → F_*(B, DT(X, Y))`,
`η ↦ (b ↦ (x ↦ η [x, b]))`, a map of k-spaces.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, (1.2) (printed
p. 7, pdf p. 7), the adjunction between smashing with a space and the function object.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def smashDTCurry (X Y : KWSpace) (B : KTopStar.Obj.{0}) :
    (DT (X.smash B) Y).right ⟶ FStarK B (DT X Y) :=
  toFStarK (A := B) (C := DT X Y)
    (curryK (dtLift (X := X) (Y := Y)
      (fun d => smashCurryK (A := X.toFunctor.obj (skInc.obj d)) (B := B)
        (C := Y.toFunctor.obj (skInc.obj d)) (dtCoord (X.smash B) Y d))
      (fun d z => (congrArg (fun q => fn (dtComp (fromK (T := DTSet (X.smash B) Y) (fromP z).2)
          d).1 q) (smk_base_left (fromP z).1)).trans
        (dtComp (fromK (T := DTSet (X.smash B) Y) (fromP z).2) d).2)
      (fun α z x => (congrArg (fun f => ap f.right (smk x (fromP z).1))
        ((fromK (T := DTSet (X.smash B) Y) (fromP z).2).nat.naturality α)).symm)))
    fun η => congrArg (toK (T := DTSet X Y)) (dtSet_ext fun d x =>
      (congrArg (fun q => fn (dtComp (fromK (T := DTSet (X.smash B) Y) η) d).1 q)
        (smk_base_right x)).trans (dtComp (fromK (T := DTSet (X.smash B) Y) η) d).2)

/-- The inverse map of (1.2) enriched, `F_*(B, DT(X, Y)) → DT(X ∧ B, Y)`,
`w ↦ ([x, b] ↦ w(b)_d x)`, a map of k-spaces.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, (1.2) (printed
p. 7, pdf p. 7), the adjunction between smashing with a space and the function object.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def smashDTUncurry (X Y : KWSpace) (B : KTopStar.Obj.{0}) :
    FStarK B (DT X Y) ⟶ (DT (X.smash B) Y).right :=
  dtLift (X := X.smash B) (Y := Y)
    (fun d => smashUncurryK (A := X.toFunctor.obj (skInc.obj d)) (B := B)
      (C := Y.toFunctor.obj (skInc.obj d))
      (uncurryK (fstarIncl B (DT X Y)) ≫ dtCoord X Y d)
      (fun b w => (dtComp (fromK (T := DTSet X Y) (fn (fromK w).1 b)) d).2)
      (fun x w => congrArg (fun p : (DT X Y).right => fn (dtComp (fromK (T := DTSet X Y) p) d).1 x)
        (fromK w).2))
    (fun d w => (dtComp (fromK (T := DTSet X Y) (fn (fromK w).1 (base B))) d).2)
    (fun α w q => smash_ind (fun x b =>
      (congrArg (fun f => ap f.right x)
        ((fromK (T := DTSet X Y) (fn (fromK w).1 b)).nat.naturality α)).symm) q)

/-- `smashDTCurry` on points: the image of `η` sends `b` to the family `x ↦ η_d [x, b]`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, (1.2) (printed
p. 7, pdf p. 7), the adjunction between smashing with a space and the function object.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem smashDTCurry_apply {X Y : KWSpace} {B : KTopStar.Obj.{0}}
    (η : (DT (X.smash B) Y).right) (b : B.right) (d : SkW)
    (x : (X.toFunctor.obj (skInc.obj d)).right) :
    ap ((fromK (T := DTSet X Y) (fn (fromK (ap (smashDTCurry X Y B) η)).1 b)).nat.app d).right x =
      ap ((fromK (T := DTSet (X.smash B) Y) η).nat.app d).right (smk x b) :=
  rfl

/-- `smashDTUncurry` on points: the image of `w` sends `[x, b]` at `d` to `w(b)_d x`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, (1.2), p. 7
(the isomorphism `DT(X ∧ B, Y) ≅ F_*(B, DT(X, Y))`; this lemma computes its inverse on points).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem smashDTUncurry_apply {X Y : KWSpace} {B : KTopStar.Obj.{0}}
    (w : FStarK B (DT X Y)) (d : SkW) (x : (X.toFunctor.obj (skInc.obj d)).right)
    (b : B.right) :
    ap ((fromK (T := DTSet (X.smash B) Y) (ap (smashDTUncurry X Y B) w)).nat.app d).right
        (smk x b) =
      ap ((fromK (T := DTSet X Y) (fn (fromK w).1 b)).nat.app d).right x :=
  rfl

/-- (1.2) enriched: `DT(X ∧ B, Y) ≅ F_*(B, DT(X, Y))` as based k-spaces (a based homeomorphism),
for every W-space `X`, `Y` in based k-spaces and every based k-space `B`;
`η ↦ (b ↦ (x ↦ η [x, b]))`. On points it is `smashHomEquivDT` (`smashDTIso_hom_homEquivDTSet`).

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, (1.2), p. 7
(the adjunction between smashing with a based space and the function object, stated there for
maps of W-spaces; here it is upgraded to an isomorphism of based k-spaces).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def smashDTIso (X Y : KWSpace) (B : KTopStar.Obj.{0}) :
    DT (X.smash B) Y ≅ FStar B (DT X Y) :=
  bIso (ap (smashDTCurry X Y B)) (ap (smashDTUncurry X Y B))
    (smashDTCurry X Y B).hom.hom.continuous (smashDTUncurry X Y B).hom.hom.continuous
    (fstarK_ext fun _ => congrArg (toK (T := DTSet X Y)) (dtSet_ext fun _ _ => rfl))
    (fun η => (WithGeneratedByTopology.equiv (X := KTest.{0}) (Y := DTSet (X.smash B) Y)).injective
      (dtSet_ext fun d q => smash_ind (fun x b =>
        (smashDTUncurry_apply _ d x b).trans (smashDTCurry_apply η b d x)) q))
    (fun w => fstarK_ext fun b =>
      (WithGeneratedByTopology.equiv (X := KTest.{0}) (Y := DTSet X Y)).injective
        (dtSet_ext fun d x => (smashDTCurry_apply _ b d x).trans (smashDTUncurry_apply w d x b)))

/-- `smashDTIso` on points is `smashHomEquivDT`: the image of the point of `DT(X ∧ B, Y)` of a map
`φ : X ∧ B → Y` is the based map `B → DT(X, Y)` that (1.2) gives for `φ`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, (1.2), p. 7
(the correspondence between maps `X ∧ B → Y` and based maps `B → DT(X, Y)`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem smashDTIso_hom_homEquivDTSet {X Y : KWSpace} {B : KTopStar.Obj.{0}}
    (φ : X.smash B ⟶ Y) (b : B.right) :
    fn (fromK (ap (smashDTIso X Y B).hom.right (toK (homEquivDTSet _ _ φ)))).1 b =
      ap (smashHomEquivDT X Y B φ).right b :=
  congrArg (toK (T := DTSet X Y)) (dtSet_ext fun _ _ => rfl)

/-- The `d`-th coordinate of composition, `DT(Y, Z) ⊗ DT(X, Y) → Map(X(d), Z(d))`,
`(g, f) ↦ g_d ∘ f_d`: kTop's `curryK` of two evaluations.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered, p. 7
(the remark that W-spaces, with the function spaces `DT(X, Y)`, form a topological category).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def dtCompCoord (X Y Z : KWSpace) (d : SkW) :
    (DT Y Z).right ⊗ (DT X Y).right ⟶
      Map (X.toFunctor.obj (skInc.obj d)).right (Z.toFunctor.obj (skInc.obj d)).right :=
  curryK (A := (X.toFunctor.obj (skInc.obj d)).right)
    (B := (DT Y Z).right ⊗ (DT X Y).right)
    (plift (plift (pfst _ _) (psnd _ _ ≫ psnd _ _ ≫ dtCoord X Y d) ≫
        uncurryK (𝟙 (Map (X.toFunctor.obj (skInc.obj d)).right
          (Y.toFunctor.obj (skInc.obj d)).right)))
      (psnd _ _ ≫ pfst _ _ ≫ dtCoord Y Z d) ≫
      uncurryK (𝟙 (Map (Y.toFunctor.obj (skInc.obj d)).right
        (Z.toFunctor.obj (skInc.obj d)).right)))

/-- Composition `DT(Y, Z) ⊗ DT(X, Y) → DT(X, Z)`, `(g, f) ↦ g ∘ f`, a map of k-spaces on the
k-product: `DT` is a topological category.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered, p. 7
(the remark that W-spaces, with the function spaces `DT(X, Y)`, form a topological category).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def dtCompK (X Y Z : KWSpace) : (DT Y Z).right ⊗ (DT X Y).right ⟶ (DT X Z).right :=
  dtLift (X := X) (Y := Z) (dtCompCoord X Y Z)
    (fun d z => (congrArg (fun y => ap ((fromK (T := DTSet Y Z) (fromP z).1).nat.app d).right y)
      (ap_base ((fromK (T := DTSet X Y) (fromP z).2).nat.app d))).trans
        (ap_base ((fromK (T := DTSet Y Z) (fromP z).1).nat.app d)))
    (fun {d d'} α z x =>
      (congrArg (fun φ => ap φ.right (ap ((fromK (T := DTSet X Y) (fromP z).2).nat.app d).right x))
        ((fromK (T := DTSet Y Z) (fromP z).1).nat.naturality α)).symm.trans
      (congrArg (fun y => ap ((fromK (T := DTSet Y Z) (fromP z).1).nat.app d').right y)
        (congrArg (fun φ => ap φ.right x)
          ((fromK (T := DTSet X Y) (fromP z).2).nat.naturality α)).symm))

/-- `dtCompK` on points is composition of maps of W-spaces: the point of `g ∘ f` in `DT(X, Z)`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered, p. 7
(the remark that W-spaces, with the function spaces `DT(X, Y)`, form a topological category).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem dtCompK_homEquivDTSet {X Y Z : KWSpace} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ap (dtCompK X Y Z) (ofP (toK (homEquivDTSet Y Z g)) (toK (homEquivDTSet X Y f))) =
      toK (homEquivDTSet X Z (f ≫ g)) :=
  congrArg (toK (T := DTSet X Z)) (dtSet_ext fun _ _ => rfl)

/-- Composition vanishes on the wedge: `0 ∘ f = 0` and `g ∘ 0 = 0`; so it factors through the smash
`DT(Y, Z) ∧ DT(X, Y)`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered, p. 7
(the enriched composition of W-spaces, here shown to be based in each variable).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem dtCompK_base (X Y Z : KWSpace) (g : (DT Y Z).right) (f : (DT X Y).right) :
    ap (dtCompK X Y Z) (ofP (base (DT Y Z)) f) = base (DT X Z) ∧
      ap (dtCompK X Y Z) (ofP g (base (DT X Y))) = base (DT X Z) :=
  ⟨congrArg (toK (T := DTSet X Z)) (dtSet_ext fun _ _ => rfl),
    congrArg (toK (T := DTSet X Z)) (dtSet_ext fun d _ =>
      ap_base ((fromK (T := DTSet Y Z) g).nat.app d))⟩

/-- Composition of `DT` as a based map out of the smash, `DT(Y, Z) ∧ DT(X, Y) → DT(X, Z)`,
`[g, f] ↦ g ∘ f`: the enrichment's composition; units, laws not written.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered, p. 7
(the remark that W-spaces, with the function spaces `DT(X, Y)`, form a topological category).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def dtSmashComp (X Y Z : KWSpace) : KTopStar.smash (DT Y Z) (DT X Y) ⟶ DT X Z :=
  bmk (smashLift (fun g f => ap (dtCompK X Y Z) (ofP g f)) (base (DT X Z))
      (fun f => (dtCompK_base X Y Z (base (DT Y Z)) f).1)
      (fun g => (dtCompK_base X Y Z g (base (DT X Y))).2))
    (continuous_quot_lift _ (dtCompK X Y Z).hom.hom.continuous)
    (dtCompK_base X Y Z (base (DT Y Z)) (base (DT X Y))).1

end KWSpace

end WSpace

/-
Multiplying discs beside the marked plane is determined by the algebra of discs.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Products.Segal
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedMulBesideValue
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalentOverNerve

/-!
# Multiplying discs beside the marked plane

* `FactorizationHomology.Bridge.exists_standard_square`: a square of families that multiplies two
  members beside a third one may be given its standard values.
* `FactorizationHomology.Bridge.exists_sendsMulBesideMarkedToTensor_of_equiv`: so may the square of
  the marked plane and two discs.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve
  PrTensor PrTensor.PrOp.Fam

noncomputable section

namespace FactorizationHomology

open Bridge MarkedPointSurface Mkd2Op Bridge.CellMap

variable {k : Type w} [CommRing k] {H : (Disk2MkdOp.{w + 1}).toSSet ⟶ PrOp.{w} k}

namespace Bridge

theorem CellMap.IsOverEquiv.isUniversalHom {X Y : PrOp.Fam.{w} k} {L : X ⟶ Y}
    (h : IsOverEquiv L) : IsUniversalHom L := by
  obtain ⟨⟨M, ⟨a⟩, ⟨b⟩⟩, -⟩ := h
  exact isUniversalHom_of_inverse M (Groupoid.inv a) (Groupoid.inv b)

section Indices

variable (hH : H ≫ PrOp.proj k = (Disk2MkdOp.{w + 1}).ι ≫ (Mkd2Op.{w + 1}).2)
  {W : PrOp.Fam.{w} k}

include hH

theorem index_keepFirstOfTriple {L : (ofHom H).obj markedDisc ⟶ W} (hL : IsOverEquiv L) (i j) :
    PrOp.Fam.Hom.index ((ofHom H).map (edgeOfPlanes (hX := isPlanes_triple)
      (hY := isPlanes_markedPlane)
      (keepFirstOfTriple markedPlane plane plane)) ≫ L) i = some j ↔ i.val = 0 := by
  obtain ⟨hm, hn, h⟩ := index_ofHom_comp (hX := isPlanes_triple) hH
    (keepFirstOfTriple markedPlane plane plane) hL
  have key : ∀ (l : Fin 3) (j : Fin 1), Fam.Hom.index
      (keepFirstOfTriple.{w} markedPlane plane plane).1 l = some j ↔ l.val = 0 := by
    intro l j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    fin_cases l
    exacts [⟨fun _ => rfl, fun _ => rfl⟩, ⟨fun h => (nomatch h), fun h => (nomatch h)⟩,
      ⟨fun h => (nomatch h), fun h => (nomatch h)⟩]
  exact (h i j).trans (key _ _)

theorem index_keepFirstOfPair {L : (ofHom H).obj markedDisc ⟶ W} (hL : IsOverEquiv L) (i j) :
    PrOp.Fam.Hom.index ((ofHom H).map (edgeOfPlanes (hX := isPlanes_pair)
      (hY := isPlanes_markedPlane)
      (keepFirstOfPair markedPlane plane)) ≫ L) i = some j ↔ i.val = 0 := by
  obtain ⟨hm, hn, h⟩ := index_ofHom_comp (hX := isPlanes_pair) hH
    (keepFirstOfPair markedPlane plane) hL
  have key : ∀ (l : Fin 2) (j : Fin 1), Fam.Hom.index
      (keepFirstOfPair.{w} markedPlane plane).1 l = some j ↔ l.val = 0 := by
    intro l j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    fin_cases l
    exacts [⟨fun _ => rfl, fun _ => rfl⟩, ⟨fun h => (nomatch h), fun h => (nomatch h)⟩]
  exact (h i j).trans (key _ _)

theorem index_keepLastTwo {L : (ofHom H).obj vPlanes ⟶ W} (hL : IsOverEquiv L) (i j) :
    PrOp.Fam.Hom.index ((ofHom H).map (edgeOfPlanes (hX := isPlanes_triple)
      (hY := isPlanes_twoPlanes)
      (keepLastTwo markedPlane plane plane)) ≫ L) i = some j ↔ i.val = j.val + 1 := by
  obtain ⟨hm, hn, h⟩ := index_ofHom_comp (hX := isPlanes_triple) hH
    (keepLastTwo markedPlane plane plane) hL
  have key : ∀ (l : Fin 3) (j : Fin 2), Fam.Hom.index
      (keepLastTwo.{w} markedPlane plane plane).1 l = some j ↔ l.val = j.val + 1 := by
    intro l j
    fin_cases l <;> fin_cases j
    exacts [⟨fun h => (nomatch h), fun h => (nomatch h)⟩,
      ⟨fun h => (nomatch h), fun h => (nomatch h)⟩,
      ⟨fun _ => rfl, fun _ => rfl⟩, ⟨fun h => (nomatch h), fun h => (nomatch h)⟩,
      ⟨fun h => (nomatch h), fun h => (nomatch h)⟩, ⟨fun _ => rfl, fun _ => rfl⟩]
  exact (h i j).trans (key _ _)

theorem index_keepPlane {L : (ofHom H).obj vPlane ⟶ W} (hL : IsOverEquiv L) (i j) :
    PrOp.Fam.Hom.index ((ofHom H).map (edgeOfPlanes (hX := isPlanes_pair)
      (hY := isPlanes_plane)
      (inertTo (markedPair markedPlane plane) (1 : Fin 2))) ≫ L) i = some j ↔ i.val = 1 := by
  obtain ⟨hm, hn, h⟩ := index_ofHom_comp (hX := isPlanes_pair) (hY := isPlanes_plane) hH
    (inertTo (markedPair markedPlane plane) (1 : Fin 2)) hL
  exact (h i j).trans (index_inertTo_eq_some.trans Fin.ext_iff)

end Indices

/-- The vertices of the square that multiplies discs beside the marked plane. -/
def fourVertices : Fin 4 → (Disk2MkdOp.{w + 1}).toSSet _⦋0⦌ :=
  ![vTriple, vPair, vPlanes, vPlane]

theorem fam_eq_of_vertexOfPlanes_eq {X Y : coveringClass.{w + 1}.Wide} {hX : IsPlanes X}
    {hY : IsPlanes Y} (h : vertexOfPlanes X hX = vertexOfPlanes Y hY) : X.fam = Y.fam :=
  OperadicNerve.vertex_injective (congrArg (fun z => z.1.1) h)

theorem fourVertices_injective : Function.Injective fourVertices.{w} := by
  have key : vPair.{w} ≠ vPlanes := fun h => by
    have e := congrArg (fun F : Families.{w + 1} => ∀ i, (F.2 i).marks = ∅)
      (fam_eq_of_vertexOfPlanes_eq h)
    have h' : ∀ i, ((markedPair plane.{w + 1} plane).fam.2 i).marks = ∅ := fun i => by
      fin_cases i <;> rfl
    exact Finset.singleton_ne_empty _ ((cast e.symm h') (0 : Fin 2))
  have hc (i : Fin 4) : (family (fourVertices.{w} i).1.1).1 = ![3, 2, 2, 1] i := by
    fin_cases i <;> rfl
  intro i j h
  have e := (hc i).symm.trans ((congrArg (fun z => (family z.1.1).1) h).trans (hc j))
  clear hc
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact absurd e (by decide)
    | exact absurd h key
    | exact absurd h.symm key

/-- Other values at four vertices. -/
theorem exists_replaced_four {K : SSet.{w + 2}} (F : K ⟶ PrOp.{w} k) {a b b' c : K _⦋0⦌}
    (hv : Function.Injective ![a, b, b', c]) {Za Zb Zb' Zc : PrOp.Fam.{w} k}
    {La : (ofHom F).obj a ⟶ Za} (ha : IsOverEquiv La) {Lb : (ofHom F).obj b ⟶ Zb}
    (hb : IsOverEquiv Lb) {Lb' : (ofHom F).obj b' ⟶ Zb'} (hb' : IsOverEquiv Lb')
    {Lc : (ofHom F).obj c ⟶ Zc} (hc : IsOverEquiv Lc) (f : SSet.Edge a b) (g : SSet.Edge b c)
    (f' : SSet.Edge a b') (g' : SSet.Edge b' c) :
    ∃ F', AreNaturallyEquivalentOver (PrOp.proj.{w} k) F F' ∧
      (∃ u, F'.app _ f.edge = PrOp.edge u ∧ Nonempty (La ≫ u ⟶ (ofHom F).map f ≫ Lb)) ∧
      (∃ u, F'.app _ g.edge = PrOp.edge u ∧ Nonempty (Lb ≫ u ⟶ (ofHom F).map g ≫ Lc)) ∧
      (∃ u, F'.app _ f'.edge = PrOp.edge u ∧ Nonempty (La ≫ u ⟶ (ofHom F).map f' ≫ Lb')) ∧
      ∃ u, F'.app _ g'.edge = PrOp.edge u ∧ Nonempty (Lb' ≫ u ⟶ (ofHom F).map g' ≫ Lc) := by
  obtain ⟨F', h, h'⟩ := exists_replaced_vertices F hv (Z := ![Za, Zb, Zb', Zc])
    (fun (i : Fin 4) => match i with
      | 0 => La
      | 1 => Lb
      | 2 => Lb'
      | 3 => Lc) fun (i : Fin 4) => match i with
      | 0 => ha
      | 1 => hb
      | 2 => hb'
      | 3 => hc
  exact ⟨F', h, h' (i := 0) (j := 1) f, h' (i := 1) (j := 3) g, h' (i := 0) (j := 2) f',
    h' (i := 2) (j := 3) g'⟩

/-- Multiplying beside the marked plane and forgetting it is forgetting it and multiplying. -/
theorem edgeOfPlanes_square : edgeOfPlanes (hX := isPlanes_triple) (hY := isPlanes_plane)
      (markedMulBeside.{w + 1} ≫ inertTo (markedPair markedPlane plane) (1 : Fin 2)) =
        edgeOfPlanes (keepLastTwo markedPlane plane plane ≫ planesMulHom) :=
  SSet.Edge.ext ((triangleOfPlanes (hY := isPlanes_pair) _ _).d₁.symm.trans
    ((Subtype.ext (isMulBesideLifts_disks (h₃ := isPlanes_triple) (h₂ := isPlanes_pair)
      (h₂' := isPlanes_twoPlanes) (h₁ := isPlanes_plane)).long_edge).trans
        (triangleOfPlanes (hY := isPlanes_twoPlanes) _ _).d₁))

section Families

variable {A M : Pr.{w, w, w+1} k} {X₃ X₂ X₂' X₁ X : PrOp.Fam.{w} k}

/-- The equivalence with `(M, A, A)` given by morphisms to `(M)` and to `(A, A)`. -/
theorem exists_isOverEquiv_triple (hX : X₃.1 = 3) (u : X₃ ⟶ single M) (q : X₃ ⟶ pair A A)
    (hu : IsUniversalHom u) (hq : IsUniversalHom q)
    (iu : ∀ i j, PrOp.Fam.Hom.index u i = some j ↔ i.val = 0)
    (iq : ∀ i j, PrOp.Fam.Hom.index q i = some j ↔ i.val = j.val + 1) :
    ∃ L : X₃ ⟶ triple M A A, IsOverEquiv L ∧ L ≫ Hom.proj (triple M A A) 0 = u ∧
      L ≫ Hom.tripleSndThd M A A = q := by
  obtain ⟨L, hL, h⟩ := exists_isOverEquiv (X := X₃) (Y := triple M A A) hX
    (fun (j : Fin 3) => match j with
      | 0 => u
      | 1 => q ≫ Hom.proj (pair A A) 0
      | 2 => q ≫ Hom.proj (pair A A) 1) (fun (j : Fin 3) i => by
        fin_cases j
        · exact iu i 0
        · exact (Hom.index_eq_some_iff q i 0).symm.trans (iq i 0)
        · exact (Hom.index_eq_some_iff q i 1).symm.trans (iq i 1))
    (fun (j : Fin 3) => by
      fin_cases j
      exacts [hu, isUniversalHom_comp hq (isUniversalHom_proj _ 0) (𝟙 _),
        isUniversalHom_comp hq (isUniversalHom_proj _ 1) (𝟙 _)])
  refine ⟨L, hL, h 0, Hom.ext_proj fun (j : Fin 2) => ?_⟩
  fin_cases j
  · exact (Category.assoc _ _ _).trans ((congrArg (L ≫ ·) (tripleSndThd_comp_proj M A).1).trans
      (h 1))
  · exact (Category.assoc _ _ _).trans ((congrArg (L ≫ ·) (tripleSndThd_comp_proj M A).2).trans
      (h 2))

/-- The equivalence with `(M, A)` given by morphisms to `(M)` and to `(A)`. -/
theorem exists_isOverEquiv_pair (hX : X₂.1 = 2) (u : X₂ ⟶ single M) (q : X₂ ⟶ single A)
    (hu : IsUniversalHom u) (hq : IsUniversalHom q)
    (iu : ∀ i j, PrOp.Fam.Hom.index u i = some j ↔ i.val = 0)
    (iq : ∀ i j, PrOp.Fam.Hom.index q i = some j ↔ i.val = 1) :
    ∃ L : X₂ ⟶ pair M A, IsOverEquiv L ∧ L ≫ Hom.proj (pair M A) 0 = u ∧
      L ≫ Hom.proj (pair M A) 1 = q := by
  obtain ⟨L, hL, h⟩ := exists_isOverEquiv (X := X₂) (Y := pair M A) hX
    (fun (j : Fin 2) => match j with
      | 0 => u
      | 1 => q) (fun (j : Fin 2) i => by
        fin_cases j
        exacts [iu i 0, iq i 0]) (fun (j : Fin 2) => by fin_cases j; exacts [hu, hq])
  exact ⟨L, hL, h 0, h 1⟩

/-- Multiplying beside a member corresponds to the tensor product beside it. -/
theorem nonempty_actionTensor [MonoidalCategory A.carrier]
    (hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier))) {f : X₃ ⟶ X₂}
    {g : X₂ ⟶ X₁} {f' : X₃ ⟶ X₂'} {g' : X₂' ⟶ X₁} {p₃ : X₃ ⟶ X} {p₂ : X₂ ⟶ X}
    {Lm : X ⟶ single M} {Lc : X₁ ⟶ single A} {Lp : X₂' ⟶ pair A A} {L₃ : X₃ ⟶ triple M A A}
    {L₂ : X₂ ⟶ pair M A} (h₃ : L₃ ≫ Hom.proj (triple M A A) 0 = p₃ ≫ Lm)
    (h₃' : L₃ ≫ Hom.tripleSndThd M A A = f' ≫ Lp) (h₂ : L₂ ≫ Hom.proj (pair M A) 0 = p₂ ≫ Lm)
    (h₂' : L₂ ≫ Hom.proj (pair M A) 1 = g ≫ Lc) (c : p₃ ⟶ f ≫ p₂) (d : f' ≫ g' ⟶ f ≫ g)
    (μ : g' ≫ Lc ⟶ Lp ≫ PrOp.Fam.tensorHom A hA) :
    Nonempty (L₃ ≫ actionTensorHom A M hA ⟶ f ≫ L₂) := by
  have e₀ : (L₃ ≫ actionTensorHom A M hA) ≫ Hom.proj (pair M A) 0 = p₃ ≫ Lm :=
    (Category.assoc _ _ _).trans ((congrArg (fun t : triple M A A ⟶ single M => L₃ ≫ t)
      (actionTensorHom_comp_proj_zero hA)).trans h₃)
  have e₀' : (f ≫ p₂) ≫ Lm = (f ≫ L₂) ≫ Hom.proj (pair M A) 0 :=
    (Category.assoc _ _ _).trans ((congrArg (fun t : X₂ ⟶ single M => f ≫ t) h₂.symm).trans
      (Category.assoc _ _ _).symm)
  have e₁ : (L₃ ≫ actionTensorHom A M hA) ≫ Hom.proj (pair M A) 1 =
      f' ≫ Lp ≫ PrOp.Fam.tensorHom A hA :=
    (Category.assoc _ _ _).trans ((congrArg (fun t : triple M A A ⟶ single A => L₃ ≫ t)
      (actionTensorHom_comp_proj hA)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (fun t : X₃ ⟶ pair A A => t ≫ PrOp.Fam.tensorHom A hA) h₃').trans
          (Category.assoc _ _ _))))
  have e₁' : (f ≫ g) ≫ Lc = (f ≫ L₂) ≫ Hom.proj (pair M A) 1 :=
    (Category.assoc _ _ _).trans ((congrArg (fun t : X₂ ⟶ single A => f ≫ t) h₂'.symm).trans
      (Category.assoc _ _ _).symm)
  exact ⟨cellOfProj fun (j : Fin 2) => match j with
    | 0 => eqToHom e₀ ≫ PrOp.Fam.whiskerRight c Lm ≫ eqToHom e₀'
    | 1 => eqToHom e₁ ≫ PrOp.Fam.whiskerLeft f' (Groupoid.inv μ) ≫
        eqToHom (Category.assoc _ _ _).symm ≫ PrOp.Fam.whiskerRight d Lc ≫ eqToHom e₁'⟩

end Families

section Square

variable {A M : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier] {K : SSet.{w + 2}}
  (F : K ⟶ PrOp.{w} k) {a b b' c m : K _⦋0⦌} {f : SSet.Edge a b} {g : SSet.Edge b c}
  {f' : SSet.Edge a b'} {g' : SSet.Edge b' c} {d : SSet.Edge a c} {p₃ : SSet.Edge a m}
  {p₂ : SSet.Edge b m}

/-- A square that multiplies two members beside a third one, in which the members of the families
are kept, may be given its standard values. -/
theorem exists_standard_square (hv : Function.Injective ![a, b, b', c])
    (tx : SSet.Edge.CompStruct f g d) (ty : SSet.Edge.CompStruct f' g' d)
    (tz : SSet.Edge.CompStruct f p₂ p₃)
    (hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)))
    (ha : ((ofHom F).obj a).1 = 3) (hb : ((ofHom F).obj b).1 = 2)
    {Lm : (ofHom F).obj m ⟶ single M} {Lc : (ofHom F).obj c ⟶ single A} (hc : IsOverEquiv Lc)
    {Lp : (ofHom F).obj b' ⟶ pair A A} (hp : IsOverEquiv Lp)
    (u₁ : IsUniversalHom ((ofHom F).map p₃ ≫ Lm)) (u₂ : IsUniversalHom ((ofHom F).map f' ≫ Lp))
    (u₃ : IsUniversalHom ((ofHom F).map p₂ ≫ Lm)) (u₄ : IsUniversalHom ((ofHom F).map g ≫ Lc))
    (i₁ : ∀ i j, PrOp.Fam.Hom.index ((ofHom F).map p₃ ≫ Lm) i = some j ↔ i.val = 0)
    (i₂ : ∀ i j, PrOp.Fam.Hom.index ((ofHom F).map f' ≫ Lp) i = some j ↔ i.val = j.val + 1)
    (i₃ : ∀ i j, PrOp.Fam.Hom.index ((ofHom F).map p₂ ≫ Lm) i = some j ↔ i.val = 0)
    (i₄ : ∀ i j, PrOp.Fam.Hom.index ((ofHom F).map g ≫ Lc) i = some j ↔ i.val = 1)
    (μ : (ofHom F).map g' ≫ Lc ⟶ Lp ≫ PrOp.Fam.tensorHom A hA) :
    ∃ F', AreNaturallyEquivalentOver (PrOp.proj.{w} k) F F' ∧
      (∃ u, F'.app _ f.edge = PrOp.edge u ∧ Nonempty (actionTensorHom A M hA ⟶ u)) ∧
      (∃ u, F'.app _ g.edge = PrOp.edge u ∧ Nonempty (Hom.proj (pair M A) 1 ⟶ u)) ∧
      (∃ u, F'.app _ f'.edge = PrOp.edge u ∧ Nonempty (Hom.tripleSndThd M A A ⟶ u)) ∧
      ∃ u, F'.app _ g'.edge = PrOp.edge u ∧ Nonempty (PrOp.Fam.tensorHom A hA ⟶ u) := by
  obtain ⟨L₃, h₃, e₃, e₃'⟩ := exists_isOverEquiv_triple ha _ _ u₁ u₂ i₁ i₂
  obtain ⟨L₂, h₂, e₂, e₂'⟩ := exists_isOverEquiv_pair hb _ _ u₃ u₄ i₃ i₄
  obtain ⟨κ⟩ := nonempty_actionTensor hA e₃ e₃' e₂ e₂' ((ofHom F).cell tz)
    (Groupoid.inv ((ofHom F).cell ty) ≫ (ofHom F).cell tx) μ
  obtain ⟨F', hF, ⟨f₀, ef, ⟨j₀⟩⟩, ⟨g₀, eg, ⟨j₁⟩⟩, ⟨f₀', ef', ⟨j₂⟩⟩, g₀', eg', ⟨j₃⟩⟩ :=
    exists_replaced_four F hv h₃ h₂ hp hc f g f' g'
  exact ⟨F', hF, ⟨f₀, ef, ⟨h₃.1.desc (κ ≫ Groupoid.inv j₀)⟩⟩,
    ⟨g₀, eg, ⟨h₂.1.desc (eqToHom e₂' ≫ Groupoid.inv j₁)⟩⟩,
    ⟨f₀', ef', ⟨h₃.1.desc (eqToHom e₃' ≫ Groupoid.inv j₂)⟩⟩,
    g₀', eg', ⟨hp.1.desc (Groupoid.inv μ ≫ Groupoid.inv j₃)⟩⟩

end Square

/-- The triangle that forgets the marked plane and multiplies, with the long edge of the other
one. -/
def forgetMulTriangle : SSet.Edge.CompStruct
    (edgeOfPlanes (hX := isPlanes_triple) (hY := isPlanes_twoPlanes)
      (keepLastTwo markedPlane.{w + 1} plane plane))
    (edgeOfPlanes (hX := isPlanes_twoPlanes) (hY := isPlanes_plane) planesMulHom)
    (edgeOfPlanes (hX := isPlanes_triple) (hY := isPlanes_plane)
      (markedMulBeside ≫ inertTo (markedPair markedPlane plane) (1 : Fin 2))) :=
  let t := triangleOfPlanes (hX := isPlanes_triple) (hY := isPlanes_twoPlanes)
    (hZ := isPlanes_plane) (keepLastTwo markedPlane.{w + 1} plane plane) planesMulHom
  SSet.Edge.CompStruct.mk t.simplex t.d₂ t.d₀
    (t.d₁.trans (congrArg SSet.Edge.edge edgeOfPlanes_square.symm))

/-- The triangle that multiplies beside the marked plane and keeps it. -/
def keepMarkedTriangle : SSet.Edge.CompStruct
    (edgeOfPlanes (hX := isPlanes_triple) (hY := isPlanes_pair) markedMulBeside.{w + 1})
    (edgeOfPlanes (hX := isPlanes_pair) (hY := isPlanes_markedPlane)
      (keepFirstOfPair markedPlane plane))
    (edgeOfPlanes (hX := isPlanes_triple) (hY := isPlanes_markedPlane)
      (keepFirstOfTriple markedPlane plane plane)) :=
  let t := triangleOfPlanes (hX := isPlanes_triple) (hY := isPlanes_pair)
    (hZ := isPlanes_markedPlane) markedMulBeside.{w + 1} (keepFirstOfPair markedPlane plane)
  SSet.Edge.CompStruct.mk t.simplex t.d₂ t.d₀ (t.d₁.trans
    (congrArg (fun m => (edgeOfPlanes (hX := isPlanes_triple) (hY := isPlanes_markedPlane) m).edge)
      markedMulBeside_comp_keepFirst))

variable {A M : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier]

/-- **Multiplying discs beside the marked plane.**  If the value at the marked plane is equivalent
to `M` and the multiplication of discs to the tensor product of `A`, a symmetric monoidal map on
marked discs is naturally equivalent to one that multiplies discs beside the marked plane by the
tensor product of `A`. -/
theorem exists_sendsMulBesideMarkedToTensor_of_equiv
    (hH : IsSymMonFunctor ((Disk2MkdOp.{w + 1}).ι ≫ (Mkd2Op.{w + 1}).2) (PrOp.proj k) H)
    (hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)))
    {Lm : (ofHom H).obj markedDisc ⟶ single M} (hm : IsOverEquiv Lm)
    {Lc : (ofHom H).obj vPlane ⟶ single A} (hc : IsOverEquiv Lc)
    {Lp : (ofHom H).obj vPlanes ⟶ pair A A} (hp : IsOverEquiv Lp)
    (μ : (ofHom H).map (edgeOfPlanes (hX := isPlanes_twoPlanes) (hY := isPlanes_plane)
      planesMulHom) ≫ Lc ⟶ Lp ≫ PrOp.Fam.tensorHom A hA) :
    ∃ H', AreNaturallyEquivalentOver (PrOp.proj.{w} k) H H' ∧
      SendsMulBesideMarkedToTensor H' A M := by
  obtain ⟨hn₃, -, -⟩ := index_ofHom (hX := isPlanes_triple) (hY := isPlanes_markedPlane) hH.1
    (keepFirstOfTriple markedPlane plane plane)
  obtain ⟨hn₂, -, -⟩ := index_ofHom (hX := isPlanes_pair) (hY := isPlanes_markedPlane) hH.1
    (keepFirstOfPair markedPlane plane)
  have u₁ := isUniversalHom_comp (isUniversalHom_ofHom (hX := isPlanes_triple)
    (hY := isPlanes_markedPlane) hH (isCoCartesianEdge_keepFirstOfTriple _ _ _)) hm.isUniversalHom
      (𝟙 _)
  have u₂ := isUniversalHom_comp (isUniversalHom_ofHom (hX := isPlanes_triple)
    (hY := isPlanes_twoPlanes) hH (isCoCartesianEdge_keepLastTwo _ _ _)) hp.isUniversalHom (𝟙 _)
  have u₃ := isUniversalHom_comp (isUniversalHom_ofHom (hX := isPlanes_pair)
    (hY := isPlanes_markedPlane) hH (isCoCartesianEdge_keepFirstOfPair _ _)) hm.isUniversalHom (𝟙 _)
  have u₄ := isUniversalHom_comp (isUniversalHom_ofHom (hX := isPlanes_pair)
    (hY := isPlanes_plane) hH (isCoCartesianEdge_inertTo (markedPair markedPlane plane)
      (1 : Fin 2))) hc.isUniversalHom (𝟙 _)
  have i₁ := index_keepFirstOfTriple hH.1 hm
  have i₂ := index_keepLastTwo hH.1 hp
  have i₃ := index_keepFirstOfPair hH.1 hm
  have i₄ := index_keepPlane hH.1 hc
  obtain ⟨F, hF, ⟨f₀, ef, ⟨φ⟩⟩, ⟨g₀, eg, ⟨ψ⟩⟩, ⟨f₀', ef', ⟨φ'⟩⟩, g₀', eg', ⟨ψ'⟩⟩ :=
    exists_standard_square H fourVertices_injective
      (triangleOfPlanes (hX := isPlanes_triple) (hY := isPlanes_pair) (hZ := isPlanes_plane)
        markedMulBeside (inertTo (markedPair markedPlane plane) (1 : Fin 2)))
      forgetMulTriangle keepMarkedTriangle hA hn₃ hn₂ hc hp u₁ u₂ u₃ u₄ i₁ i₂ i₃ i₄ μ
  obtain ⟨H', hH', h⟩ := exists_sendsMulBesideMarkedToTensor F A M hA
    (isMulBesideLifts_disks (h₃ := isPlanes_triple) (h₂ := isPlanes_pair)
      (h₂' := isPlanes_twoPlanes) (h₁ := isPlanes_plane))
    ((congrArg (F.app _) (SSet.Edge.CompStruct.d₂ _)).trans ef) φ
    ((congrArg (F.app _) (SSet.Edge.CompStruct.d₀ _)).trans eg) ψ
    ((congrArg (F.app _) (SSet.Edge.CompStruct.d₂ _)).trans ef') φ'
    ((congrArg (F.app _) (SSet.Edge.CompStruct.d₀ _)).trans eg') ψ'
  exact ⟨H', hF.trans_of_nerve hH', h⟩

end Bridge

end FactorizationHomology

end

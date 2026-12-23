/-
Unions of tagged cubes as formal unions of pieces with a marked subset.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.DefectPieces
import Canon.Lemmas.FieldTheoryResults.DefectTriple.TaggedSelections

/-!
# Tagged cubes as formal unions of pieces

A union of tagged cubes is the formal union of its cubes.  An embedding of tagged unions is the
family of its restrictions to the single cubes, so on spaces of maps this is a homeomorphism.

See more: Ayala–Francis–Tanaka, *Factorization homology of stratified spaces*, Section 2.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.TaggedCubes.toPieces d n`: the functor, continuous and keeping
  disjointness.
* `FieldTheoryResults.DefectTriple.TaggedCubes.exists_homeomorph_toPieces`: the homeomorphism.
-/

open CategoryTheory Set Topology InfinityCat FactorizationHomology ChainFactorization
open FactorizationHomology.CubeDeformation

noncomputable section

namespace FieldTheoryResults.DefectTriple.TaggedCubes

variable {d n : ℕ}

variable (d n) in
/-- One cube of a union with its mark and tag. -/
abbrev one (marked split : Bool) : TaggedCubes d n :=
  ⟨⟨1, fun _ => marked⟩, fun _ => split⟩

variable (a : TaggedCubes d n)

/-- One cube inside the union. -/
abbrev oneIncl (c : Fin a.toMarked.card) :
    one d n (a.toMarked.marked c) (a.split c) ⟶ a :=
  inclOf (M := fun c => one d n (a.toMarked.marked c) (a.split c))
    (Equiv.sigmaUnique _ _) (fun _ _ => rfl) (fun _ _ => rfl) c

/-- A union is the disjoint union of its cubes. -/
theorem isDisjointUnion_oneIncl :
    IsDisjointUnion (points d n) (fun c => one d n (a.toMarked.marked c) (a.split c)) a (oneIncl a) :=
  isDisjointUnion_inclOf _ _ _

variable {a} {b : TaggedCubes d n}

/-- The image of the cube `c` is inside the cube it goes to. -/
theorem range_oneIncl_comp_subset (f : a ⟶ b) (c : Fin a.toMarked.card) :
    range ((points d n).map (oneIncl a c ≫ f)) ⊆
      range ((points d n).map (oneIncl b (target f.1.1 c))) := by
  rintro _ ⟨⟨u, y⟩, rfl⟩
  refine ⟨((0 : Fin 1), (f.1.1.map (c, y)).2), Prod.ext ?_ rfl⟩
  exact (fst_map_eq_target f.1.1 c y).symm

/-- An embedding restricted to one cube, in the cube it goes to. -/
def component (f : a ⟶ b) (c : Fin a.toMarked.card) :
    one d n (a.toMarked.marked c) (a.split c) ⟶
      one d n (b.toMarked.marked (target f.1.1 c)) (b.split (target f.1.1 c)) :=
  ((hasSelections_points d n).exists_comp_eq (isDisjointUnion_oneIncl b) _ _
    (range_oneIncl_comp_subset f c)).choose

/-- The component in the whole union is the restriction. -/
theorem component_comp_oneIncl (f : a ⟶ b) (c : Fin a.toMarked.card) :
    component f c ≫ oneIncl b _ = oneIncl a c ≫ f :=
  ((hasSelections_points d n).exists_comp_eq (isDisjointUnion_oneIncl b) _ _
    (range_oneIncl_comp_subset f c)).choose_spec

/-- An embedding of single cubes as one of pieces. -/
def toPieceHom {m s m' s' : Bool} (g : one d n m s ⟶ one d n m' s') :
    DefectPiece.cube d n m s ⟶ DefectPiece.cube d n m' s' :=
  ⟨g.1.1, g.1.2.1, g.1.2.2, g.2 0⟩

/-- Embeddings of single cubes are embeddings of pieces. -/
def oneHomEquiv (m s m' s' : Bool) :
    (one d n m s ⟶ one d n m' s') ≃ₜ
      (DefectPiece.cube d n m s ⟶ DefectPiece.cube d n m' s') where
  toFun := toPieceHom
  invFun g := ⟨⟨g.1, g.2.1, g.2.2.1⟩, fun _ h => g.2.2.2 h⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- The cubes of a union as a formal union. -/
abbrev piecesObj (a : TaggedCubes d n) : DefectUnion d n :=
  ⟨a.toMarked.card, fun c => DefectPiece.cube d n (a.toMarked.marked c) (a.split c)⟩

/-- A point of the formal union as a point of the union. -/
abbrev piecesPoint (p : (piecesObj a).Pts) : (points d n).obj a :=
  (p.1, p.2.2)

/-- The restrictions of an embedding to the cubes. -/
abbrev piecesData (f : a ⟶ b) : FormalUnion.Data (piecesObj a) (piecesObj b) :=
  fun c => ⟨target f.1.1 c, toPieceHom (component f c)⟩

/-- The restrictions move points as the embedding does. -/
theorem piecesPoint_mapPts (f : a ⟶ b) (p : (piecesObj a).Pts) :
    piecesPoint (FormalUnion.mapPts (piecesData f) p) = (points d n).map f (piecesPoint p) := by
  obtain ⟨c, u, y⟩ := p
  have h := congrArg (fun g : one d n (a.toMarked.marked c) (a.split c) ⟶ b =>
    g.1.1.map (u, y)) (component_comp_oneIncl f c)
  exact Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Points of the formal union are those of the union. -/
theorem bijective_piecesPoint (a : TaggedCubes d n) :
    Function.Bijective (piecesPoint (a := a)) :=
  ⟨fun ⟨c, u, y⟩ ⟨c', u', y'⟩ h => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    obtain rfl : u = u' := Subsingleton.elim (α := Fin 1) _ _
    rfl, fun ⟨c, y⟩ => ⟨⟨c, 0, y⟩, rfl⟩⟩

/-- The restrictions of an embedding are injective together. -/
theorem injective_mapPts_piecesData (f : a ⟶ b) :
    Function.Injective (FormalUnion.mapPts (piecesData f)) := fun p q h =>
  (bijective_piecesPoint a).1 <| f.1.1.injective_map <|
    (piecesPoint_mapPts f p).symm.trans ((congrArg piecesPoint h).trans (piecesPoint_mapPts f q))

/-- The restrictions determine the embedding. -/
theorem eq_of_piecesData {f g : a ⟶ b} (h : piecesData f = piecesData g) : f = g := by
  refine (isDisjointUnion_oneIncl a).hom_ext fun c => ?_
  have key : ∀ (j : Fin b.toMarked.card) (u : one d n (a.toMarked.marked c) (a.split c) ⟶
      one d n (b.toMarked.marked j) (b.split j)) (j' : Fin b.toMarked.card)
      (u' : one d n (a.toMarked.marked c) (a.split c) ⟶ one d n (b.toMarked.marked j') (b.split j')),
      (⟨j, toPieceHom u⟩ : Σ k, ((piecesObj a).atom c ⟶ (piecesObj b).atom k)) =
        ⟨j', toPieceHom u'⟩ → u ≫ oneIncl b j = u' ≫ oneIncl b j' := by
    intro j u j' u' h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj h
    rw [(oneHomEquiv _ _ _ _).injective (eq_of_heq h)]
  rw [← component_comp_oneIncl f c, ← component_comp_oneIncl g c]
  exact key _ _ _ _ (congrFun h c)

/-- A factorisation of a restriction through a cube is the component. -/
theorem piecesData_eq (f : a ⟶ b) (c : Fin a.toMarked.card) (j : Fin b.toMarked.card)
    (u : one d n (a.toMarked.marked c) (a.split c) ⟶ one d n (b.toMarked.marked j) (b.split j))
    (hu : u ≫ oneIncl b j = oneIncl a c ≫ f) : piecesData f c = ⟨j, toPieceHom u⟩ := by
  have hj : j = target f.1.1 c :=
    congrArg (fun g : one d n (a.toMarked.marked c) (a.split c) ⟶ b =>
      (g.1.1.map ((0 : Fin 1), origin)).1) hu
  subst hj
  rw [((hasSelections_points d n).isEmbedding_comp (isDisjointUnion_oneIncl b) _ _).injective
    (show u ≫ oneIncl b _ = component f c ≫ oneIncl b _ from
      hu.trans (component_comp_oneIncl f c).symm)]

variable (d n) in
/-- **Unions of tagged cubes as formal unions of their cubes.** -/
def toPieces : TaggedCubes d n ⥤ DefectUnion d n where
  obj := piecesObj
  map f := ⟨piecesData f, injective_mapPts_piecesData f⟩
  map_id a := Subtype.ext (funext fun c => by
    refine (piecesData_eq (𝟙 a) c c (𝟙 _) ?_).trans rfl
    rw [Category.id_comp, Category.comp_id])
  map_comp {a b e} f g := Subtype.ext (funext fun c => by
    refine (piecesData_eq (f ≫ g) c _ (component f c ≫ component g (target f.1.1 c)) ?_).trans rfl
    rw [Category.assoc, component_comp_oneIncl, ← Category.assoc, component_comp_oneIncl,
      Category.assoc])

/-- Points of the formal union of the cubes are naturally those of the union. -/
theorem piecesPoint_map (f : a ⟶ b) (p : (piecesObj a).Pts) :
    piecesPoint ((FormalUnion.points (DefectPiece.points d n)).map ((toPieces d n).map f) p) =
      (points d n).map f (piecesPoint p) :=
  piecesPoint_mapPts f p

/-- The cubes as formal unions keep embeddings disjoint. -/
theorem keepsDisjoint_toPieces :
    KeepsDisjoint (points d n) (FormalUnion.points (DefectPiece.points d n)) (toPieces d n) :=
  ⟨fun {a b} f _ => ((toPieces d n).map f).2, fun {a a' b} f g h => disjoint_left.2 <| by
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact disjoint_left.1 h ⟨piecesPoint p, (piecesPoint_map f p).symm⟩
      ⟨piecesPoint q, ((piecesPoint_map g q).symm.trans (congrArg piecesPoint hq))⟩⟩

/-- The restrictions to cubes depend continuously on the embedding. -/
theorem continuous_toPieces_map (a b : TaggedCubes d n) :
    Continuous fun f : a ⟶ b => (toPieces d n).map f := by
  refine Continuous.subtype_mk (continuous_pi fun c => ?_) _
  refine continuous_iff_continuousAt.2 fun f₀ => ?_
  let j := target f₀.1.1 c
  have ht : Continuous fun f : a ⟶ b => target f.1.1 c :=
    (continuous_target c).comp (continuous_subtype_val.comp continuous_subtype_val)
  have hopen : IsOpen {f : a ⟶ b | target f.1.1 c = j} := (isOpen_discrete {j}).preimage ht
  refine ContinuousOn.continuousAt ?_ (hopen.mem_nhds rfl)
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  have hu : ∀ f : {f : a ⟶ b | target f.1.1 c = j}, ∃ u : one d n (a.toMarked.marked c)
      (a.split c) ⟶ one d n (b.toMarked.marked j) (b.split j),
      u ≫ oneIncl b j = oneIncl a c ≫ f.1 := fun ⟨f, (hf : target f.1.1 c = j)⟩ => by
    change ∃ u : one d n (a.toMarked.marked c) (a.split c) ⟶
      one d n (b.toMarked.marked j) (b.split j), u ≫ oneIncl b j = oneIncl a c ≫ f
    rw [← hf]
    exact ⟨component f c, component_comp_oneIncl f c⟩
  choose u hu using hu
  have hcu : Continuous u :=
    ((hasSelections_points d n).isEmbedding_comp (isDisjointUnion_oneIncl b) j _).continuous_iff.2
      (((continuous_comp _ _ _).comp
        (continuous_const.prodMk continuous_subtype_val)).congr fun f => (hu f).symm)
  exact ((continuous_sigmaMk (σ := fun k => ((piecesObj a).atom c ⟶ (piecesObj b).atom k))
      (i := j)).comp ((oneHomEquiv _ _ _ _).continuous.comp hcu)).congr
    fun f => (piecesData_eq f.1 c j _ (hu f)).symm

/-- **On spaces of maps the cubes as formal unions are a homeomorphism.** -/
theorem exists_homeomorph_toPieces (a b : TaggedCubes d n) :
    ∃ e : (a ⟶ b) ≃ₜ ((toPieces d n).obj a ⟶ (toPieces d n).obj b),
      ∀ f, e f = (toPieces d n).map f := by
  let r : (piecesObj a ⟶ piecesObj b) → ∀ c, one d n (a.toMarked.marked c) (a.split c) ⟶ b :=
    fun F c => (oneHomEquiv _ _ _ _).symm (F.1 c).2 ≫ oneIncl b (F.1 c).1
  have hr : Continuous r := continuous_pi fun c =>
    (continuous_sigma (f := fun z : Σ j, ((piecesObj a).atom c ⟶ (piecesObj b).atom j) =>
      (oneHomEquiv _ _ _ _).symm z.2 ≫ oneIncl b z.1) fun j => ((continuous_comp _ _ _).comp
        ((oneHomEquiv _ _ _ _).symm.continuous.prodMk
          (continuous_const (y := oneIncl b j))))).comp
      ((continuous_apply c).comp continuous_subtype_val)
  have hp : ∀ F c (y : Cube n),
      (points d n).map (r F c) ((0 : Fin 1), y) =
        piecesPoint (FormalUnion.mapPts F.1 ⟨c, 0, y⟩) := fun F c y => by
    change (_, _) = _
    rfl
  have hsurj : ∀ F, ∃ f : a ⟶ b, ∀ c, oneIncl a c ≫ f = r F c := fun F => by
    refine (isDisjointUnion_oneIncl a).2.2.2.2 b (r F) (fun c => (r F c).1.1.injective_map)
      fun c c' hne => disjoint_left.2 ?_
    rintro _ ⟨⟨u, y⟩, rfl⟩ ⟨⟨u', y'⟩, hq⟩
    obtain rfl : u = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : u' = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [hp, hp] at hq
    exact hne (congrArg Sigma.fst (F.2 ((bijective_piecesPoint b).1 hq))).symm
  choose g hg using hsurj
  have hgF : ∀ F, (toPieces d n).map (g F) = F := fun F => Subtype.ext (funext fun c =>
    (piecesData_eq (g F) c (F.1 c).1 _ (hg F c).symm).trans
      (congrArg (Sigma.mk (F.1 c).1) ((oneHomEquiv _ _ _ _).apply_symm_apply _)))
  refine ⟨{ toFun := fun f => (toPieces d n).map f
            invFun := g
            left_inv := fun f => eq_of_piecesData (congrArg Subtype.val (hgF _))
            right_inv := hgF
            continuous_toFun := continuous_toPieces_map a b
            continuous_invFun :=
              ((isDisjointUnion_oneIncl a).2.2.2.1 b).continuous_iff.2
                (hr.congr fun F => funext fun c => (hg F c).symm) }, fun _ => rfl⟩

/-- Every union of cubes of pieces is isomorphic to the cubes of a tagged union. -/
theorem exists_iso_piecesObj {S : DefectUnion d n} (hS : DefectUnion.All DefectPiece.IsDisk S) :
    ∃ a : TaggedCubes d n, (DefectUnion.All DefectPiece.IsSplitDisk S → IsSplit a) ∧
      Nonempty ((toPieces d n).obj a ≅ S) := by
  choose m s e using fun i => hS i
  let a : TaggedCubes d n := ⟨⟨S.card, m⟩, s⟩
  refine ⟨a, fun hs i => ?_, ?_⟩
  · obtain ⟨m', ⟨u⟩⟩ := hs i
    exact (DefectPiece.split_of_hom ((e i).some.inv ≫ u.hom) rfl).1
  · have hinj : ∀ {k : ℕ} {x y : Fin k → DefectPiece d n} (g : ∀ i, x i ⟶ y i),
        Function.Injective (FormalUnion.mapPts
          (a := (⟨k, x⟩ : DefectUnion d n)) (b := ⟨k, y⟩) fun i => ⟨i, g i⟩) := by
      rintro k x y g ⟨i, p⟩ ⟨i', p'⟩ h
      obtain ⟨rfl, h⟩ := Sigma.mk.inj h
      exact congrArg (Sigma.mk i) (DefectPiece.injective_map (g i) (eq_of_heq h))
    exact ⟨⟨⟨fun i => ⟨i, (e i).some.inv⟩, hinj (fun i => (e i).some.inv)⟩,
      ⟨fun i => ⟨i, (e i).some.hom⟩, hinj (fun i => (e i).some.hom)⟩,
      Subtype.ext (funext fun i => congrArg (Sigma.mk i) (e i).some.inv_hom_id),
      Subtype.ext (funext fun i => congrArg (Sigma.mk i) (e i).some.hom_inv_id)⟩⟩

/-- A disjoint union moves along an isomorphism of the union. -/
theorem isDisjointUnion_comp_iso {C : Type*} [Category C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
    {U : C ⥤ Type*} (hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2)
    {ι : Type} {M : ι → C} {S S' : C} {inc : ∀ i, M i ⟶ S} (h : IsDisjointUnion U M S inc)
    (e : S ≅ S') : IsDisjointUnion U M S' fun i => inc i ≫ e.hom := by
  have hb := bijective_map_iso (U := U) e
  refine ⟨fun i => injective_map_comp (h.1 i) hb.1, fun i j hij => ?_, ?_, fun Z => ?_,
    fun Z f hf hd => ?_⟩
  · simp only [range_map_comp']
    exact (disjoint_image_iff hb.1).2 (h.2.1 hij)
  · simp only [range_map_comp', ← image_iUnion, h.2.2.1, image_univ]
    exact hb.2.range_eq
  · have he : IsEmbedding fun g : S' ⟶ Z => e.hom ≫ g :=
      Function.LeftInverse.isEmbedding (f := fun g : S ⟶ Z => e.inv ≫ g)
        (fun g => by simp) (continuous_precomp hC e.inv Z) (continuous_precomp hC e.hom Z)
    convert (h.2.2.2.1 Z).comp he using 1
    funext g i
    exact Category.assoc _ _ _
  · obtain ⟨g, hg⟩ := h.2.2.2.2 Z f hf hd
    exact ⟨e.inv ≫ g, fun i => by rw [Category.assoc, Iso.hom_inv_id_assoc, hg]⟩

/-- **The cubes of a disjoint union of tagged unions are the disjoint union of the cubes.** -/
theorem exists_union_toPieces (ι : Type) [Finite ι] (M : ι → TaggedCubes d n) :
    ∃ (S : TaggedCubes d n) (inc : ∀ i, M i ⟶ S), IsDisjointUnion (points d n) M S inc ∧
      IsDisjointUnion (FormalUnion.points (DefectPiece.points d n))
        (fun i => (toPieces d n).obj (M i)) ((toPieces d n).obj S)
        fun i => (toPieces d n).map (inc i) := by
  obtain ⟨a, inc, h, -, -⟩ := exists_isDisjointUnion ι M
  obtain ⟨S, incD, hD, hP⟩ := FormalUnion.exists_isDisjointUnion DefectPiece.continuous_comp ι
    fun i => (toPieces d n).obj (M i)
  obtain ⟨b, -, ⟨φ⟩⟩ := exists_iso_piecesObj (S := S)
    (hP DefectPiece.IsDisk fun i c => ⟨_, _, ⟨Iso.refl _⟩⟩)
  have full : ∀ {x y : TaggedCubes d n} (F : (toPieces d n).obj x ⟶ (toPieces d n).obj y),
      ∃ f, (toPieces d n).map f = F := fun {x y} F =>
    let ⟨e, he⟩ := exists_homeomorph_toPieces x y
    ⟨e.symm F, (he _).symm.trans (e.apply_symm_apply F)⟩
  obtain ⟨u, hu⟩ := hD.2.2.2.2 _ (fun i => (toPieces d n).map (inc i))
    (fun i => FormalUnion.injective_map _) fun i j hij => keepsDisjoint_toPieces.2 _ _ (h.2.1 hij)
  choose g hg using fun i => full (incD i ≫ φ.inv)
  obtain ⟨w, hw⟩ := h.2.2.2.2 b g (fun i => (g i).1.1.injective_map) fun i j hij => by
    have hd := hD.2.1 hij
    refine disjoint_left.2 ?_
    rintro _ ⟨⟨c, y⟩, rfl⟩ ⟨⟨c', y'⟩, hq⟩
    have h₁ := piecesPoint_map (g i) ⟨c, 0, y⟩
    have h₂ := piecesPoint_map (g j) ⟨c', 0, y'⟩
    have h₃ := (bijective_piecesPoint b).1 (h₁.trans (hq.symm.trans h₂.symm))
    rw [hg, hg] at h₃
    replace h₃ := ((FormalUnion.points (DefectPiece.points d n)).map_comp_apply _ _ _).symm.trans
      (h₃.trans ((FormalUnion.points (DefectPiece.points d n)).map_comp_apply _ _ _))
    exact disjoint_left.1 hd ⟨_, rfl⟩
      ⟨_, ((bijective_map_iso (U := FormalUnion.points (DefectPiece.points d n)) φ.symm).1 h₃).symm⟩
  obtain ⟨t, ht⟩ := full (φ.hom ≫ u)
  have hv : ∀ i, (toPieces d n).map (inc i) ≫ (toPieces d n).map w ≫ φ.hom = incD i := fun i => by
    rw [← Category.assoc, ← Functor.map_comp, hw, hg, Category.assoc, φ.inv_hom_id,
      Category.comp_id]
  let e : S ≅ (toPieces d n).obj a :=
    { hom := u
      inv := (toPieces d n).map w ≫ φ.hom
      hom_inv_id := hD.hom_ext fun i => by
        rw [← Category.assoc, hu, hv, Category.comp_id]
      inv_hom_id := by
        have hwt : w ≫ t = 𝟙 a := h.hom_ext fun i => by
          obtain ⟨e, he⟩ := exists_homeomorph_toPieces (M i) a
          refine e.injective ?_
          rw [he, he, Category.comp_id, Functor.map_comp, Functor.map_comp, ht, ← Category.assoc,
            ← Category.assoc, Category.assoc ((toPieces d n).map (inc i)), hv, hu]
        rw [Category.assoc, ← ht, ← Functor.map_comp, hwt, (toPieces d n).map_id] }
  refine ⟨a, inc, h, ?_⟩
  have := isDisjointUnion_comp_iso (FormalUnion.continuous_comp DefectPiece.continuous_comp) hD e
  exact (congrArg (IsDisjointUnion _ _ _) (funext hu)).mp this

end FieldTheoryResults.DefectTriple.TaggedCubes

end

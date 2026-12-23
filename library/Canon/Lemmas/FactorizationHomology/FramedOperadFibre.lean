import Canon.FactorizationHomology.FramedOperad
import Canon.Lemmas.InfinityCat.CoherentDiscrete
import Canon.Lemmas.InfinityCat.CoCartesian

/-!
# The one-member part of the operadic nerve of framed manifolds

A class of framed embeddings that is closed under composition gives a topological category of
pieces, and its homotopy coherent nerve is a part of `FrOp n` over the pointed set `⟨1⟩`.  For
all framed embeddings this part is the whole fibre of `FrOp.proj n` over `⟨1⟩`; for the
rectilinear embeddings of cubes in cubes it is `CubeUnions n`.

## Main definitions and results

* `FactorizationHomology.FrFam.singleHom`: the morphism of one-member families of an embedding.
* `FactorizationHomology.EmbClass`, `EmbClass.Obj`, `EmbClass.functor`, `EmbClass.nerveMap`:
  the topological category of a class of embeddings and the map from its nerve to `FrOp n`.
* `FactorizationHomology.EmbClass.nerveMap_app_injective`, `EmbClass.range_nerveMap_app`: this
  map is injective, with image the simplices that consist of embeddings in the class.
* `FactorizationHomology.range_nerveMap_all`, `range_nerveMap_rect`: the two special cases.
-/

universe w

open CategoryTheory Simplicial Opposite Topology MonoidalCategory InfinityCat

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

namespace FrFam

/-- The morphism from the family with the one member `P` to the family with the one member `Q`
given by an embedding of `P` in `Q`. -/
def singleHom {P Q : Piece n} (e : Emb1 P Q) : single.{w} P ⟶ single Q :=
  ⟨fun _ => Sum.inr ⟨0, e⟩, fun i i' _ _ _ h => (h (Subsingleton.elim (α := Fin 1) i i')).elim⟩

theorem singleHom_id (P : Piece n) : singleHom.{w} (Emb1.id P) = 𝟙 (single P) :=
  Subtype.ext (funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl)

theorem singleHom_comp {P Q R : Piece n} (e : Emb1 P Q) (e' : Emb1 Q R) :
    singleHom.{w} (e'.comp e) = singleHom e ≫ singleHom e' :=
  Subtype.ext (funext fun _ => rfl)

theorem singleHom_injective {P Q : Piece n} :
    Function.Injective (singleHom : Emb1 P Q → (single.{w} P ⟶ single Q)) := fun _ _ h =>
  eq_of_heq (Sigma.mk.inj (Sum.inr.inj (congrFun (congrArg Subtype.val h) 0))).2

theorem continuous_singleHom {P Q : Piece n} :
    Continuous (singleHom : Emb1 P Q → (single.{w} P ⟶ single Q)) :=
  Continuous.subtype_mk (continuous_pi fun _ =>
    continuous_inr.comp (continuous_sigmaMk.comp continuous_id)) _

/-- The space of embeddings of `P` in `Q` is a subspace of the space of morphisms between the
one-member families. -/
theorem isEmbedding_singleHom {P Q : Piece n} :
    IsEmbedding (singleHom : Emb1 P Q → (single.{w} P ⟶ single Q)) :=
  IsEmbedding.of_comp continuous_singleHom ((continuous_apply 0).comp continuous_subtype_val)
    (IsEmbedding.inr.comp IsEmbedding.sigmaMk)

theorem simplexMap_naturality {X Y : FrFam.{w} n} {d d' : SimplexCategoryᵒᵖ} (f : d ⟶ d')
    (e : (SimplicialCategory.sHom X Y).obj d) (t : stdSimplex ℝ (Fin (d'.unop.len + 1))) :
    simplexMap ((SimplicialCategory.sHom X Y).map f e) t =
      simplexMap e (stdSimplex.map f.unop t) :=
  rfl

theorem simplexMap_homEquiv' {X Y : FrFam.{w} n} (f : X ⟶ Y)
    (t : stdSimplex ℝ (Fin ((op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.len + 1))) :
    simplexMap (SimplicialCategory.homEquiv' X Y f) t = f := by
  rw [homEquiv'_eq]
  rfl

/-- The index maps of the morphisms at the points of a simplex of coherence data all agree with
that of the path without intermediate vertex. -/
theorem index_simplexMap {J : Type} [LinearOrder J]
    (S : EnrichedFunctor SSet.{0} (SimplicialThickening J) (FrFam.{w} n))
    {i j : SimplicialThickening J} (hij : i.as ≤ j.as) {d : SimplexCategoryᵒᵖ}
    (e : (i ⟶[SSet] j).obj d) (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    Hom.index (simplexMap ((S.map i j).app d e) t) =
      Hom.index ((CoherentNerve.underlying S).map (CoherentNerve.edgePath i.as j.as hij)) := by
  have : PreconnectedSpace (stdSimplex ℝ (Fin (d.unop.len + 1))) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ _).isPreconnected
  refine (((isLocallyConstant_hom_index (S.obj i) (S.obj j)).comp_continuous
    (simplexMap ((S.map i j).app d e)).continuous).apply_eq_of_preconnectedSpace t
      (stdSimplex.vertex 0)).trans ?_
  let p : i ⟶ j := (e : ComposableArrows (i ⟶ j) d.unop.len).obj 0
  have h0 : simplexMap ((S.map i j).app d e) (stdSimplex.vertex 0) =
      (CoherentNerve.underlying S).map p := by
    rw [CoherentNerve.underlying_map, homEquiv'_symm_eq]
    have h := NatTrans.naturality_apply (S.map i j) (SimplexCategory.const ⦋0⦌ d.unop 0).op e
    have h' : (i ⟶[SSet] j).map (SimplexCategory.const ⦋0⦌ d.unop 0).op e =
        SimplicialCategory.homEquiv' i j p := ComposableArrows.ext₀ rfl
    rw [h'] at h
    refine Eq.trans ?_ (congrArg TopCat.toSSetObj₀Equiv h).symm
    refine congrArg (simplexMap ((S.map i j).app d e)) ?_
    rw [← stdSimplex.map_vertex (S := ℝ) (fun _ : Fin 1 => (0 : Fin (d.unop.len + 1))) 0]
    exact congrArg (stdSimplex.map (fun _ : Fin 1 => (0 : Fin (d.unop.len + 1))))
      (Subsingleton.elim _ _)
  refine (congrArg Hom.index h0).trans ?_
  exact (CoherentNerve.map_underlying_eq_of_hom (isConstantOnEdges_indexFunctor n) S
    (CoherentNerve.edgePathHom p)).symm

end FrFam

/-- A class of framed embeddings between pieces that is closed under composition. -/
structure EmbClass (n : ℕ) where
  /-- The embeddings in the class. -/
  mem : ∀ {P Q : Piece n}, Emb1 P Q → Prop
  comp_mem : ∀ {P Q R : Piece n} {e : Emb1 P Q} {e' : Emb1 Q R},
    mem e → mem e' → mem (e'.comp e)

namespace EmbClass

/-- The class of all framed embeddings. -/
def all (n : ℕ) : EmbClass n where
  mem _ := True
  comp_mem _ _ := trivial

/-- The class of the rectilinear embeddings of cubes in cubes. -/
def rect (n : ℕ) : EmbClass n where
  mem e := e.IsRect
  comp_mem {P Q R e e'} h h' := by
    rcases P with k | M
    · rcases Q with l | M'
      · rcases R with m | M''
        · exact IsRectPair.comp h h'
        · exact h'.elim
      · exact h.elim
    · exact h.elim

variable (A : EmbClass n)

/-- The pieces whose identity lies in a class of embeddings. -/
def Obj : Type w := ULift.{w} {P : Piece n // A.mem (Emb1.id P)}

instance instCategory : Category.{0} A.Obj where
  Hom a b := {e : Emb1 a.down.1 b.down.1 // A.mem e}
  id a := ⟨Emb1.id _, a.down.2⟩
  comp f g := ⟨g.1.comp f.1, A.comp_mem f.2 g.2⟩
  id_comp f := Subtype.ext (Emb1.comp_id f.1)
  comp_id f := Subtype.ext (Emb1.id_comp f.1)
  assoc f g h := Subtype.ext (Emb1.comp_assoc h.1 g.1 f.1).symm

instance instTopologicalSpaceHom (a b : A.Obj) : TopologicalSpace (a ⟶ b) :=
  inferInstanceAs (TopologicalSpace {e : Emb1 a.down.1 b.down.1 // A.mem e})

theorem continuous_comp (a b c : A.Obj) : Continuous fun p : (a ⟶ b) × (b ⟶ c) => p.1 ≫ p.2 :=
  Continuous.subtype_mk ((Emb1.continuous_comp _ _ _).comp
    ((continuous_subtype_val.comp continuous_snd).prodMk
      (continuous_subtype_val.comp continuous_fst))) _

instance instEnrichedOrdinaryCategory : EnrichedOrdinaryCategory TopCat.{0} A.Obj where
  Hom a b := TopCat.of (a ⟶ b)
  id a := TopCat.ofHom ⟨fun _ => 𝟙 a, continuous_const⟩
  comp a b c := TopCat.ofHom ⟨fun p => p.1 ≫ p.2, A.continuous_comp a b c⟩
  id_comp a b := by ext f; exact Category.id_comp (f : a ⟶ b)
  comp_id a b := by ext f; exact Category.comp_id (f : a ⟶ b)
  assoc a b c d := by ext f; exact Category.assoc (f.1 : a ⟶ b) f.2.1 f.2.2
  homEquiv {a b} :=
    { toFun := fun f => TopCat.ofHom ⟨fun _ => f, continuous_const⟩
      invFun := fun g => g PUnit.unit
      left_inv := fun f => rfl
      right_inv := fun g => by ext; rfl }
  homEquiv_id a := rfl
  homEquiv_comp f g := rfl

instance instSimplicialCategory : SimplicialCategory A.Obj :=
  TransportEnrichment.enrichedOrdinaryCategory (C := A.Obj) TopCat.toSSet
    SingularUnit.unitHomEquiv (fun _ _ => rfl)

/-- The inclusion of the mapping spaces. -/
def homMap (a b : Obj.{w} A) :
    TopCat.of (a ⟶ b) ⟶ TopCat.of (FrFam.single.{w} a.down.1 ⟶ FrFam.single b.down.1) :=
  TopCat.ofHom ⟨fun e => FrFam.singleHom e.1,
    FrFam.continuous_singleHom.comp continuous_subtype_val⟩

theorem mono_homMap (a b : Obj.{w} A) : Mono (A.homMap a b) :=
  (TopCat.mono_iff_injective _).2 fun _ _ h => Subtype.ext (FrFam.singleHom_injective h)

/-- The simplicial functor that sends a piece to its one-member family. -/
def functor : EnrichedFunctor SSet.{0} (Obj.{w} A) (FrFam.{w} n) where
  obj a := FrFam.single a.down.1
  map a b := TopCat.toSSet.map (A.homMap a b)
  map_id a := by
    refine (Category.assoc _ _ _).trans ?_
    rw [← Functor.map_comp]
    refine congrArg (fun f => Functor.LaxMonoidal.ε TopCat.toSSet ≫ TopCat.toSSet.map f) ?_
    ext u
    exact FrFam.singleHom_id _
  map_comp a b c := by
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    rw [Functor.LaxMonoidal.μ_natural]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg (fun f => Functor.LaxMonoidal.μ TopCat.toSSet _ _ ≫ TopCat.toSSet.map f) ?_
    ext p
    exact FrFam.singleHom_comp _ _

/-- The map from the homotopy coherent nerve of the category of a class of embeddings to
`FrOp n`. -/
def nerveMap : SimplicialNerve (Obj.{w} A) ⟶ FrOp.{w} n where
  app d := ↾fun S => EnrichedFunctor.comp SSet S A.functor
  naturality d d' f := by
    ext S
    rfl

theorem nerveMap_app_injective (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((nerveMap.{w} A).app d) := by
  rintro ⟨o₁, m₁, _, _⟩ ⟨o₂, m₂, _, _⟩ h
  have ho : o₁ = o₂ := funext fun i => by
    have h1 : FrFam.single.{w} (o₁ i).down.1 = FrFam.single (o₂ i).down.1 :=
      congrFun (congrArg EnrichedFunctor.obj h) i
    exact ULift.ext _ _ (Subtype.ext (congrFun (eq_of_heq (Sigma.mk.inj h1).2) 0))
  subst ho
  have hm : m₁ = m₂ := funext fun i => funext fun j => by
    have := A.mono_homMap (o₁ i) (o₁ j)
    have h' := congrFun (congrFun (eq_of_heq (EnrichedFunctor.mk.inj h).2) i) j
    exact (cancel_mono (TopCat.toSSet.map (A.homMap (o₁ i) (o₁ j)))).1 h'
  subst hm
  rfl

/-- A morphism of families consists of embeddings in the class, none of the members going to
the base point. -/
def IsIn {X Y : FrFam.{w} n} (f : X ⟶ Y) : Prop :=
  ∀ i : Fin X.card, ∃ (j : Fin Y.card) (e : Emb1 (X.piece i) (Y.piece j)),
    f.1 i = Sum.inr ⟨j, e⟩ ∧ A.mem e

theorem isIn_singleHom {a b : A.Obj} (e : a ⟶ b) : A.IsIn (FrFam.singleHom.{w} e.1) :=
  fun _ => ⟨0, e.1, rfl, e.2⟩

theorem exists_eq_singleHom {a b : A.Obj}
    {f : FrFam.single.{w} a.down.1 ⟶ FrFam.single b.down.1} (hf : A.IsIn f) :
    ∃ e : a ⟶ b, f = FrFam.singleHom e.1 := by
  obtain ⟨j, e, he, hm⟩ := hf (0 : Fin 1)
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact ⟨⟨e, hm⟩, Subtype.ext (funext fun i => by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact he)⟩

/-- The image of the map from the nerve: the simplices whose vertices are one-member families
and whose coherence data consist of embeddings in the class. -/
theorem range_nerveMap_app (d : SimplexCategoryᵒᵖ) :
    Set.range ((nerveMap.{w} A).app d) =
      Set.ofPred fun S : (FrOp.{w} n).obj d => (∀ i, (S.obj i).card = 1) ∧
        ∀ (i j : SimplicialThickening (ULift (Fin (d.unop.len + 1)))) (d' : SimplexCategoryᵒᵖ)
          (e : (i ⟶[SSet] j).obj d'), ∀ t, A.IsIn (FrFam.simplexMap ((S.map i j).app d' e) t) := by
  ext S
  constructor
  · rintro ⟨T, rfl⟩
    exact ⟨fun _ => rfl, fun i j d' e t =>
      A.isIn_singleHom (TopCat.toSSetObjEquiv _ d' ((T.map i j).app d' e) t)⟩
  · rintro ⟨hcard, hin⟩
    obtain ⟨o, m, hid, hcomp⟩ := S
    have hobj : ∀ i, ∃ a : A.Obj, o i = FrFam.single a.down.1 := fun i => by
      obtain ⟨t⟩ : Nonempty (stdSimplex ℝ (Fin ((op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.len + 1))) :=
        ⟨stdSimplex.vertex 0⟩
      have h : ∀ k, ∃ (l : Fin (o i).card) (ε : Emb1 ((o i).piece k) ((o i).piece l)),
          (𝟙 (o i) : o i ⟶ o i).1 k = Sum.inr ⟨l, ε⟩ ∧ A.mem ε := by
        have h1 := hin i i _ (SimplicialCategory.homEquiv' i i (𝟙 i)) t
        have h2 : (m i i).app _ (SimplicialCategory.homEquiv' i i (𝟙 i)) =
            SimplicialCategory.homEquiv' (o i) (o i) (𝟙 (o i)) := by
          rw [CoherentNerve.homEquiv'_id, CoherentNerve.homEquiv'_id, ← hid i]
          rfl
        rw [h2, FrFam.simplexMap_homEquiv'] at h1
        exact h1
      have hX : (o i).card = 1 := hcard i
      generalize o i = X at h hX ⊢
      obtain ⟨⟨k⟩, P⟩ := X
      obtain rfl : k = 1 := hX
      obtain ⟨l, ε, hε, hm⟩ := h 0
      obtain rfl : l = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : Emb1.id (P 0) = ε := eq_of_heq (Sigma.mk.inj (Sum.inr.inj hε)).2
      exact ⟨⟨P 0, hm⟩, congrArg (Sigma.mk (⟨1⟩ : ULift ℕ))
        (funext fun k => congrArg P (Subsingleton.elim _ _))⟩
    choose a ha using hobj
    obtain rfl : o = fun i => FrFam.single (a i).down.1 := funext ha
    have hlift : ∀ (i j : SimplicialThickening (ULift (Fin (d.unop.len + 1)))) (d' : SimplexCategoryᵒᵖ)
        (e : (i ⟶[SSet] j).obj d'),
        ∃ E : C(stdSimplex ℝ (Fin (d'.unop.len + 1)), TopCat.of (a i ⟶ a j)),
          ∀ t, FrFam.singleHom (E t).1 = FrFam.simplexMap ((m i j).app d' e) t := by
      intro i j d' e
      choose E hE using fun t => A.exists_eq_singleHom (hin i j d' e t)
      refine ⟨⟨E, ?_⟩, fun t => (hE t).symm⟩
      refine (FrFam.isEmbedding_singleHom.comp IsEmbedding.subtypeVal).continuous_iff.2 ?_
      exact (FrFam.simplexMap ((m i j).app d' e)).continuous.congr hE
    choose E hE using hlift
    let l : ∀ i j : SimplicialThickening (ULift (Fin (d.unop.len + 1))),
        (i ⟶[SSet] j) ⟶ TopCat.toSSet.obj (TopCat.of (a i ⟶ a j)) := fun i j =>
      { app := fun d' => ↾fun e => (TopCat.toSSetObjEquiv _ d').symm (E i j d' e)
        naturality := fun d' d'' f => by
          ext e
          apply (TopCat.toSSetObjEquiv _ d'').injective
          ext t
          refine Subtype.ext (FrFam.singleHom_injective.{w} ?_)
          change FrFam.singleHom (E i j d'' ((i ⟶[SSet] j).map f e) t).1 =
            FrFam.singleHom (E i j d' e (stdSimplex.map f.unop t)).1
          rw [hE, hE, NatTrans.naturality_apply (m i j) f e]
          rfl }
    have hl : ∀ i j, l i j ≫ TopCat.toSSet.map (A.homMap (a i) (a j)) = m i j := fun i j => by
      ext d' e
      apply (TopCat.toSSetObjEquiv _ d').injective
      ext t
      exact hE i j d' e t
    have hmono : ∀ i j, Mono (TopCat.toSSet.map (A.homMap (a i) (a j))) := fun i j =>
      have := A.mono_homMap (a i) (a j)
      inferInstance
    refine ⟨⟨a, l, fun i => ?_, fun i j k => ?_⟩, ?_⟩
    · have := hmono i i
      rw [← cancel_mono (TopCat.toSSet.map (A.homMap (a i) (a i))), Category.assoc, hl, hid]
      exact (A.functor.map_id (a i)).symm
    · have := hmono i k
      rw [← cancel_mono (TopCat.toSSet.map (A.homMap (a i) (a k))), Category.assoc, hl, hcomp,
        ← hl i j, ← hl j k, ← tensorHom_comp_tensorHom, Category.assoc, Category.assoc]
      exact congrArg _ (A.functor.map_comp (a i) (a j) (a k)).symm
    · exact EnrichedFunctor.ext _ (fun _ => rfl) fun i j =>
        (Category.comp_id _).trans (hl i j)

end EmbClass

/-- A simplex of `FrOp n` lies over `⟨1⟩` exactly when its vertices are one-member families
and no morphism of its coherence data sends a member to the base point. -/
theorem mem_underlying_proj_iff {d : SimplexCategoryᵒᵖ} (S : (FrOp.{w} n).obj d) :
    S ∈ (InfinityCat.underlying (FrOp.proj n)).obj d ↔
      (∀ i, (S.obj i).card = 1) ∧
        ∀ (i j : SimplicialThickening (ULift (Fin (d.unop.len + 1)))) (d' : SimplexCategoryᵒᵖ)
          (e : (i ⟶[SSet] j).obj d'),
          ∀ t, (EmbClass.all n).IsIn (FrFam.simplexMap ((S.map i j).app d' e) t) := by
  constructor
  · intro h
    obtain ⟨ψ, hψ⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 h
    have hobj : ∀ i, (S.obj i).card = 1 := fun i =>
      (congrArg (fun x : ComposableArrows FinPtd.{w} d.unop.len => (x.obj i.as.down).card) hψ).symm
    refine ⟨hobj, fun i j d' e t k => ?_⟩
    have hij : i.as ≤ j.as := SimplicialThickening.Path.le
      ((e : ComposableArrows (i ⟶ j) d'.unop.len).obj 0)
    have h1 : ((FrOp.proj n).app d S : ComposableArrows FinPtd.{w} d.unop.len).map
          (homOfLE (show i.as.down ≤ j.as.down from hij)) k =
        FrFam.Hom.index ((CoherentNerve.underlying S).map
          (CoherentNerve.edgePath i.as j.as hij)) k := rfl
    have h2 := Functor.congr_hom hψ.symm (homOfLE (show i.as.down ≤ j.as.down from hij))
    rw [← FrFam.index_simplexMap S hij e t] at h1
    have hne : FrFam.Hom.index (FrFam.simplexMap ((S.map i j).app d' e) t) k ≠ none := by
      rw [← h1, h2]
      have key : ∀ {X Y X' Y' : FinPtd.{w}} (a : X = X') (b : Y' = Y) (g : X' ⟶ Y') (k : Fin X.card),
          (∀ k, g k ≠ none) → (eqToHom a ≫ g ≫ eqToHom b) k ≠ none := by
        intro X Y X' Y' a b g k hg
        subst a b
        simpa using hg k
      exact key _ _ _ k fun k => Option.some_ne_none _
    generalize hf : (FrFam.simplexMap ((S.map i j).app d' e) t) = f at hne ⊢
    rcases hs : f.1 k with u | ⟨l, ε⟩
    · exact (hne (by rw [FrFam.Hom.index, hs]; rfl)).elim
    · exact ⟨l, ε, rfl, trivial⟩
  · intro h
    obtain ⟨T, rfl⟩ := (EmbClass.range_nerveMap_app (EmbClass.all n) d).ge h
    refine (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const _ _ 0, ?_⟩
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun a b g => funext fun k => ?_
    obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl

/-- The fibre of `FrOp n` over `⟨1⟩` is the homotopy coherent nerve of the topological category
of pieces and framed embeddings. -/
theorem range_nerveMap_all (d : SimplexCategoryᵒᵖ) :
    Set.range ((EmbClass.nerveMap.{w} (EmbClass.all n)).app d) =
      (InfinityCat.underlying (FrOp.proj.{w} n)).obj d := by
  ext S
  rw [EmbClass.range_nerveMap_app]
  exact (mem_underlying_proj_iff S).symm

/-- `CubeUnions n` is the homotopy coherent nerve of the topological category of disjoint
unions of cubes and rectilinear embeddings. -/
theorem range_nerveMap_rect (d : SimplexCategoryᵒᵖ) :
    Set.range ((EmbClass.nerveMap.{w} (EmbClass.rect n)).app d) = (CubeUnions.{w} n).obj d := by
  ext S
  rw [EmbClass.range_nerveMap_app]
  constructor
  · intro h
    refine ⟨(mem_underlying_proj_iff S).2 ⟨h.1, fun i j d' e t k => ?_⟩, fun i j d' e t k => ?_⟩
    · obtain ⟨l, ε, hε, -⟩ := h.2 i j d' e t k
      exact ⟨l, ε, hε, trivial⟩
    · obtain ⟨l, ε, hε, hm⟩ := h.2 i j d' e t k
      rw [FrFam.Slot.IsRect, hε]
      exact hm
  · intro h
    obtain ⟨hc, hin⟩ := (mem_underlying_proj_iff S).1 h.1
    refine ⟨hc, fun i j d' e t k => ?_⟩
    obtain ⟨l, ε, hε, -⟩ := hin i j d' e t k
    have hr := h.2 i j d' e t k
    rw [FrFam.Slot.IsRect, hε] at hr
    exact ⟨l, ε, hε, hr⟩

end FactorizationHomology

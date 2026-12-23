/-
The split union of a union of plain cubes and a union of slices.
-/
import Canon.Lemmas.ChainFactorization.CubeMonoidalMaps
import Canon.Lemmas.FactorizationHomology.Properties.Lift
import Canon.Lemmas.FactorizationHomology.Properties.PieceUnion
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Biproduct.ObjectPairs
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Biproduct.PlainEmbeddings
import Canon.Lemmas.FieldTheoryResults.DefectTriple.CentreConfigurations
import Canon.Lemmas.FieldTheoryResults.DefectTriple.TaggedCubes

/-!
# Split unions from pairs of unions of cubes

A union of `n`-cubes and a union of `d`-cubes give the split union of as many plain and marked
pieces.  Embeddings between such unions are pairs of embeddings of the plain and of the marked
pieces, so they are pairs of rectilinear embeddings up to homotopy, and disjoint unions of pairs
go to disjoint unions.

See more: Ayala–Francis–Tanaka, *Factorization homology of stratified spaces*, Theorem 2.15.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.kindsHomeomorph`: embeddings of split unions are pairs.
* `FieldTheoryResults.DefectTriple.splitUnion`: the functor.
* `FieldTheoryResults.DefectTriple.exists_homotopyEquiv_splitUnion_map`
* `FieldTheoryResults.DefectTriple.exists_union_splitUnion`
-/

open CategoryTheory Topology InfinityCat FactorizationHomology ChainFactorization
open FactorizationHomology.CubeDeformation

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {d n : ℕ}

/-- Pairs of a union of `n`-cubes and a union of `d`-cubes. -/
abbrev CubePairs (d n : ℕ) : Type 1 :=
  ObjectPairs (CubeObj n) (CubeObj d)

/-- The pieces of one mark of a pair. -/
abbrev kindObj (a : CubePairs d n) (β : Bool) : MarkedCubes d n :=
  ⟨bif β then a.2.down else a.1.down, fun _ => β⟩

/-- The pieces of both marks, numbered. -/
def kindsEquiv (a : CubePairs d n) :
    (Σ β, Fin (kindObj a β).card) ≃ Fin (Nat.card (Σ β, Fin (kindObj a β).card)) :=
  Finite.equivFin _

/-- The split union of the pieces of a pair. -/
def pairUnion (a : CubePairs d n) : TaggedCubes d n :=
  ⟨⟨Nat.card (Σ β, Fin (kindObj a β).card), fun c => ((kindsEquiv a).symm c).1⟩, fun _ => true⟩

/-- The union of a pair is split. -/
theorem isSplit_pairUnion (a : CubePairs d n) : TaggedCubes.IsSplit (pairUnion a) :=
  fun _ => rfl

/-- The pieces keep their marks in the union. -/
theorem marked_kindsEquiv (a : CubePairs d n) (β : Bool) (c : Fin (kindObj a β).card) :
    (pairUnion a).toMarked.marked (kindsEquiv a ⟨β, c⟩) = β :=
  congrArg Sigma.fst ((kindsEquiv a).symm_apply_apply ⟨β, c⟩)

/-- The pieces of one mark inside the union. -/
abbrev kindIncl (β : Bool) (a : CubePairs d n) : kindObj a β ⟶ (pairUnion a).toMarked :=
  MarkedCubes.inclOf (M := kindObj a) (S := (pairUnion a).toMarked) (kindsEquiv a)
    (marked_kindsEquiv a) β

/-- The union is the disjoint union of its pieces of the two marks. -/
theorem isDisjointUnion_kindIncl (a : CubePairs d n) :
    IsDisjointUnion (MarkedCubes.points d n) (kindObj a) (pairUnion a).toMarked
      fun β => kindIncl β a :=
  MarkedCubes.isDisjointUnion_inclOf (M := kindObj a) (S := (pairUnion a).toMarked)
    (kindsEquiv a) (marked_kindsEquiv a)

/-- The pieces of one mark are embedded with a smooth inverse. -/
theorem hasSmoothInverse_kindIncl (β : Bool) (a : CubePairs d n) :
    (kindIncl β a).1.HasSmoothInverse :=
  (Emb1.isUnion_inclCubes (kindsEquiv a)).hasSmoothInverse β

section Lift

variable {x : MarkedCubes d n} {b : CubePairs d n} {β : Bool}

/-- An embedding that lands in pieces of one mark has values in their image. -/
theorem range_subset_of_marked (f : x ⟶ (pairUnion b).toMarked)
    (hf : ∀ c, (pairUnion b).toMarked.marked (target f.1 c) = β) :
    Set.range f.1.map ⊆ Set.range (kindIncl β b).1.map := by
  rintro _ ⟨⟨c, y⟩, rfl⟩
  obtain ⟨⟨γ, a⟩, ha⟩ := (kindsEquiv b).surjective (target f.1 c)
  obtain rfl : β = γ :=
    ((hf c).symm.trans (congrArg _ ha.symm)).trans (marked_kindsEquiv b γ a)
  exact ⟨(a, (f.1.map (c, y)).2), Prod.ext (ha.trans (fst_map_eq_target f.1 c y).symm) rfl⟩

/-- An embedding that lands in pieces of one mark, as an embedding in them. -/
def kindLift (f : x ⟶ (pairUnion b).toMarked)
    (hf : ∀ c, (pairUnion b).toMarked.marked (target f.1 c) = β) : x ⟶ kindObj b β :=
  ⟨Emb1.lift (hasSmoothInverse_kindIncl β b) f.1 (range_subset_of_marked f hf), by
    have h := Emb1.comp_lift (hasSmoothInverse_kindIncl β b) f.1 (range_subset_of_marked f hf)
    refine ⟨fun q => ?_, fun q hq t => ?_⟩
    · refine ((kindIncl β b).2.1 _).symm.trans ?_
      refine Iff.trans ?_ (f.2.1 q)
      rw [← DFunLike.congr_fun (congrArg Emb1.map h) q]
      rfl
    · have hp := DFunLike.congr_fun (congrArg Emb1.path h) (q, t)
      change (1 : GLn n) * _ = _ at hp
      rw [one_mul] at hp
      exact hp ▸ f.2.2 q hq t⟩

/-- The lift followed by the inclusion is the embedding. -/
theorem kindLift_comp (f : x ⟶ (pairUnion b).toMarked)
    (hf : ∀ c, (pairUnion b).toMarked.marked (target f.1 c) = β) :
    kindLift f hf ≫ kindIncl β b = f :=
  Subtype.ext (Emb1.comp_lift (hasSmoothInverse_kindIncl β b) f.1 (range_subset_of_marked f hf))

/-- Embeddings in pieces of one mark are determined in the union. -/
theorem kindIncl_injective {f g : x ⟶ kindObj b β}
    (h : f ≫ kindIncl β b = g ≫ kindIncl β b) : f = g :=
  Subtype.ext (Emb1.comp_left_injective _ (congrArg Subtype.val h))

end Lift

section Glue

variable {a b : CubePairs d n}

/-- Pieces of different marks have disjoint images. -/
theorem disjoint_kinds (g : ∀ β, kindObj a β ⟶ kindObj b β) :
    Pairwise fun i j => Disjoint
      (Set.range ((MarkedCubes.points d n).map (g i ≫ kindIncl i b)))
      (Set.range ((MarkedCubes.points d n).map (g j ≫ kindIncl j b))) := fun i j hij => by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  exact Set.disjoint_left.1 ((isDisjointUnion_kindIncl b).2.1 hij) ⟨(g i).1.map p, rfl⟩
    ⟨(g j).1.map q, hq⟩

/-- The embedding of unions given by embeddings of the pieces of the two marks. -/
def kindsGlue (g : ∀ β, kindObj a β ⟶ kindObj b β) :
    (pairUnion a).toMarked ⟶ (pairUnion b).toMarked :=
  ((isDisjointUnion_kindIncl a).2.2.2.2 (pairUnion b).toMarked (fun β => g β ≫ kindIncl β b)
    (fun β => (g β ≫ kindIncl β b).1.injective_map) (disjoint_kinds g)).choose

/-- The restrictions of the glued embedding are the given ones. -/
theorem kindIncl_comp_kindsGlue (g : ∀ β, kindObj a β ⟶ kindObj b β) (β : Bool) :
    kindIncl β a ≫ kindsGlue g = g β ≫ kindIncl β b :=
  ((isDisjointUnion_kindIncl a).2.2.2.2 (pairUnion b).toMarked (fun β => g β ≫ kindIncl β b)
    (fun β => (g β ≫ kindIncl β b).1.injective_map) (disjoint_kinds g)).choose_spec β

/-- The glued embedding respects the tags. -/
theorem respectsTags_kindsGlue (g : ∀ β, kindObj a β ⟶ kindObj b β) :
    TaggedCubes.RespectsTags (pairUnion a) (pairUnion b) (kindsGlue g) := fun c _ => by
  refine ⟨rfl, ?_⟩
  obtain ⟨⟨β, p⟩, rfl⟩ := (kindsEquiv a).surjective c
  have h := congrArg (fun k => target k.1 p) (kindIncl_comp_kindsGlue g β)
  simp only [TaggedCubes.target_comp_marked] at h
  refine (marked_kindsEquiv a β p).trans ((marked_kindsEquiv b β (target (g β).1 p)).symm.trans ?_)
  exact congrArg (pairUnion b).toMarked.marked h.symm

/-- An embedding that respects the tags keeps the marks. -/
theorem marked_target_kindIncl (f : pairUnion a ⟶ pairUnion b) (β : Bool)
    (c : Fin (kindObj a β).card) :
    (pairUnion b).toMarked.marked (target (kindIncl β a ≫ f.1).1 c) = β := by
  rw [TaggedCubes.target_comp_marked]
  exact (f.2 _ rfl).2.symm.trans (marked_kindsEquiv a β c)

variable (a b) in
/-- **Embeddings of split unions are pairs of embeddings of the pieces of the two marks.** -/
def kindsHomeomorph : (pairUnion a ⟶ pairUnion b) ≃ₜ ∀ β, kindObj a β ⟶ kindObj b β where
  toFun f β := kindLift (kindIncl β a ≫ f.1) (marked_target_kindIncl f β)
  invFun g := ⟨kindsGlue g, respectsTags_kindsGlue g⟩
  left_inv f := Subtype.ext <| (isDisjointUnion_kindIncl a).hom_ext fun β =>
    (kindIncl_comp_kindsGlue _ β).trans (kindLift_comp _ (marked_target_kindIncl f β))
  right_inv g := funext fun β => kindIncl_injective <|
    (kindLift_comp _ (marked_target_kindIncl ⟨kindsGlue g, respectsTags_kindsGlue g⟩ β)).trans
      (kindIncl_comp_kindsGlue g β)
  continuous_toFun := continuous_pi fun β =>
    (Emb1.continuous_lift _ _ (continuous_subtype_val.comp
      ((MarkedCubes.continuous_comp _ _ _).comp
        ((continuous_const (y := kindIncl β a)).prodMk continuous_subtype_val))) fun f =>
      range_subset_of_marked _ (marked_target_kindIncl f β)).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine ((isDisjointUnion_kindIncl a).2.2.2.1 _).continuous_iff.2 (continuous_pi fun β => ?_)
    have hc : Continuous fun g : (∀ β, kindObj a β ⟶ kindObj b β) => g β ≫ kindIncl β b := by
      have h₁ := MarkedCubes.continuous_comp (kindObj a β) (kindObj b β) (pairUnion b).toMarked
      have h₂ : Continuous fun g : (∀ β, kindObj a β ⟶ kindObj b β) => (g β, kindIncl β b) :=
        (continuous_apply β).prodMk continuous_const
      exact Continuous.comp' h₁ h₂
    exact hc.congr fun g => (kindIncl_comp_kindsGlue g β).symm

end Glue

section Functor

variable (h : d ≤ n)

/-- The embeddings of the pieces of each mark of an embedding of pairs. -/
def kindMap {a b : CubePairs d n} (f : a ⟶ b) : ∀ β, kindObj a β ⟶ kindObj b β
  | false => (plainFunctor d n).map f.1
  | true => (sliceEmbedding h).map f.2

/-- Identities give identities of the pieces. -/
theorem kindMap_id (a : CubePairs d n) : ∀ β, kindMap h (𝟙 a) β = 𝟙 _
  | false => (plainFunctor d n).map_id a.1
  | true => (sliceEmbedding h).map_id a.2

/-- Composites give composites of the pieces. -/
theorem kindMap_comp {a b c : CubePairs d n} (f : a ⟶ b) (g : b ⟶ c) :
    ∀ β, kindMap h (f ≫ g) β = kindMap h f β ≫ kindMap h g β
  | false => (plainFunctor d n).map_comp f.1 g.1
  | true => (sliceEmbedding h).map_comp f.2 g.2

/-- The pieces depend continuously on the embedding. -/
theorem continuous_kindMap (a b : CubePairs d n) :
    Continuous fun f : a ⟶ b => kindMap h f :=
  continuous_pi fun β => by
    cases β
    · exact (continuous_plainFunctor_map d n a.1 b.1).comp continuous_fst
    · exact (continuous_sliceEmbedding_map h a.2 b.2).comp continuous_snd

/-- The split unions of pairs, as a functor. -/
def splitUnion : CubePairs d n ⥤ TaggedCubes d n where
  obj := pairUnion
  map {a b} f := (kindsHomeomorph a b).symm (kindMap h f)
  map_id a := Subtype.ext <| (isDisjointUnion_kindIncl a).hom_ext fun β => by
    refine (kindIncl_comp_kindsGlue _ β).trans ?_
    rw [kindMap_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  map_comp {a b c} f g := Subtype.ext <| (isDisjointUnion_kindIncl a).hom_ext fun β => by
    refine (kindIncl_comp_kindsGlue _ β).trans ?_
    change _ = kindIncl β a ≫ kindsGlue (kindMap h f) ≫ kindsGlue (kindMap h g)
    rw [kindMap_comp, ← Category.assoc (kindIncl β a), kindIncl_comp_kindsGlue, Category.assoc,
      Category.assoc, kindIncl_comp_kindsGlue]

/-- The functor is continuous. -/
theorem continuous_splitUnion_map (a b : CubePairs d n) :
    Continuous fun f : a ⟶ b => (splitUnion h).map f :=
  (kindsHomeomorph a b).symm.continuous.comp (continuous_kindMap h a b)

/-- The restriction of the embedding of unions to the pieces of a mark. -/
theorem kindIncl_comp_splitUnion_map {a b : CubePairs d n} (f : a ⟶ b) (β : Bool) :
    kindIncl β a ≫ ((splitUnion h).map f).1 = kindMap h f β ≫ kindIncl β b :=
  kindIncl_comp_kindsGlue _ β

/-- The functor keeps embeddings disjoint. -/
theorem keepsDisjoint_splitUnion :
    KeepsDisjoint (pairPoints (CubeObj.points n) (CubeObj.points d)) (TaggedCubes.points d n)
      (splitUnion h) := by
  refine ⟨fun f _ => ((splitUnion h).map f).1.1.injective_map, fun {a a' b} f g hfg => ?_⟩
  obtain ⟨h₁, h₂⟩ := (disjoint_range_pairPoints_iff f g).1 hfg
  have hd : ∀ β, Disjoint (Set.range (kindMap h f β).1.map) (Set.range (kindMap h g β).1.map) := by
    intro β
    cases β
    · exact (keepsDisjoint_plainFunctor d n).2 f.1 g.1 h₁
    · exact (keepsDisjoint_sliceEmbedding h).2 f.2 g.2 h₂
  have hm : ∀ {a : CubePairs d n} (f : a ⟶ b) (p : (pairUnion a).toMarked.pts), ∃ β q,
      ((splitUnion h).map f).1.1.map p = (kindIncl β b).1.map ((kindMap h f β).1.map q) := by
    intro a f p
    obtain ⟨⟨β, c⟩, hc⟩ := (kindsEquiv a).surjective p.1
    refine ⟨β, (c, p.2), Eq.trans ?_ (DFunLike.congr_fun (congrArg Emb1.map
      (congrArg Subtype.val (kindIncl_comp_splitUnion_map h f β))) (c, p.2))⟩
    exact congrArg ((splitUnion h).map f).1.1.map (Prod.ext hc.symm rfl :
      p = (kindIncl β a).1.map (c, p.2))
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  obtain ⟨β, x, hx⟩ := hm f p
  obtain ⟨γ, y, hy⟩ := hm g q
  have he : (kindIncl γ b).1.map ((kindMap h g γ).1.map y) =
      (kindIncl β b).1.map ((kindMap h f β).1.map x) := hy.symm.trans (hq.trans hx)
  by_cases hβ : β = γ
  · subst hβ
    exact Set.disjoint_left.1 (hd β) ⟨x, rfl⟩ ⟨y, (kindIncl β b).1.injective_map he⟩
  · exact Set.disjoint_left.1 ((isDisjointUnion_kindIncl b).2.1 hβ) ⟨_, rfl⟩ ⟨_, he⟩

/-- **Embeddings of split unions are pairs of rectilinear embeddings up to homotopy.** -/
theorem exists_homotopyEquiv_splitUnion_map (a b : CubePairs d n) :
    ∃ e : ContinuousMap.HomotopyEquiv (a ⟶ b) ((splitUnion h).obj a ⟶ (splitUnion h).obj b),
      ∀ f, e.toFun f = (splitUnion h).map f := by
  obtain ⟨e₁, he₁⟩ := exists_homotopyEquiv_plainFunctor_map (d := d) a.1 b.1
  obtain ⟨e₂, he₂⟩ := exists_homotopyEquiv_sliceEmbedding (n := n) h (a := a.2) (b := b.2)
  let P : ((kindObj a false ⟶ kindObj b false) × (kindObj a true ⟶ kindObj b true)) ≃ₜ
      ∀ β, kindObj a β ⟶ kindObj b β :=
    { toFun := fun p β => match β with
        | false => p.1
        | true => p.2
      invFun := fun g => (g false, g true)
      left_inv := fun _ => rfl
      right_inv := fun g => funext fun β => by cases β <;> rfl
      continuous_toFun := continuous_pi fun β => by
        cases β
        exacts [continuous_fst, continuous_snd]
      continuous_invFun := (continuous_apply _).prodMk (continuous_apply _) }
  refine ⟨((e₁.prodCongr e₂).trans P.toHomotopyEquiv).trans
    (kindsHomeomorph a b).symm.toHomotopyEquiv, fun f => ?_⟩
  change (kindsHomeomorph a b).symm (P (e₁.toFun f.1, e₂.toFun f.2)) = _
  rw [he₁, he₂]
  refine congrArg (kindsHomeomorph a b).symm (funext fun β => ?_)
  cases β <;> rfl

/-- **Finitely many pairs have a union that the functor keeps.** -/
theorem exists_union_splitUnion (ι : Type) [Finite ι] (M : ι → CubePairs d n) :
    ∃ (S : CubePairs d n) (inc : ∀ i, M i ⟶ S),
      IsDisjointUnion (pairPoints (CubeObj.points n) (CubeObj.points d)) M S inc ∧
      IsDisjointUnion (TaggedCubes.points d n) (fun i => (splitUnion h).obj (M i))
        ((splitUnion h).obj S) fun i => (splitUnion h).map (inc i) := by
  obtain ⟨S₁, ⟨e₁⟩⟩ := exists_cubeObj_equiv fun i => (M i).1
  obtain ⟨S₂, ⟨e₂⟩⟩ := exists_cubeObj_equiv fun i => (M i).2
  let S : CubePairs d n := (S₁, S₂)
  let inc : ∀ i, M i ⟶ S := fun i =>
    (⟨Emb1.inclCubes e₁ i, Emb1.isRect_inclCubes e₁ i⟩,
      ⟨Emb1.inclCubes e₂ i, Emb1.isRect_inclCubes e₂ i⟩)
  refine ⟨S, inc, isDisjointUnion_objectPairs (isDisjointUnion_cubeObj _ S₁ e₁)
    (isDisjointUnion_cubeObj _ S₂ e₂), ?_⟩
  let eK : ∀ β, (Σ i, Fin (kindObj (M i) β).card) ≃ Fin (kindObj S β).card := fun β =>
    match β with
    | false => e₁
    | true => e₂
  let E : (Σ i, Fin (pairUnion (M i)).toMarked.card) ≃ Fin (pairUnion S).toMarked.card :=
    (((Equiv.sigmaCongrRight fun i => (kindsEquiv (M i)).symm).trans
      ({ toFun := fun p => ⟨p.2.1, p.1, p.2.2⟩
         invFun := fun p => ⟨p.2.1, p.1, p.2.2⟩
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl } :
        (Σ i, Σ β, Fin (kindObj (M i) β).card) ≃ Σ β, Σ i, Fin (kindObj (M i) β).card)).trans
      (Equiv.sigmaCongrRight eK)).trans (kindsEquiv S)
  have hE : ∀ i β c, E ⟨i, kindsEquiv (M i) ⟨β, c⟩⟩ = kindsEquiv S ⟨β, eK β ⟨i, c⟩⟩ :=
    fun i β c => congrArg
      (fun q : Σ γ, Fin (kindObj (M i) γ).card => kindsEquiv S ⟨q.1, eK q.1 ⟨i, q.2⟩⟩)
      ((kindsEquiv (M i)).symm_apply_apply ⟨β, c⟩)
  have hS : ∀ i c, (pairUnion S).toMarked.marked (E ⟨i, c⟩) =
      (pairUnion (M i)).toMarked.marked c := fun i c => marked_kindsEquiv S _ _
  refine Eq.mp (congrArg (IsDisjointUnion _ _ _) (funext fun i => ?_))
    (TaggedCubes.isDisjointUnion_inclOf (M := fun i => pairUnion (M i)) (S := pairUnion S) E hS
      fun _ _ => rfl)
  refine Subtype.ext ((isDisjointUnion_kindIncl (M i)).hom_ext fun β => ?_)
  refine Eq.trans ?_ (kindIncl_comp_splitUnion_map h (inc i) β).symm
  refine Subtype.ext (Emb1.ext (ContinuousMap.ext fun p => ?_) (ContinuousMap.ext fun q => ?_))
  · refine Eq.trans (b := (kindIncl β S).1.map (eK β ⟨i, p.1⟩, p.2))
      (Prod.ext (hE i β p.1) rfl) (congrArg (kindIncl β S).1.map ?_)
    cases β
    · rfl
    · exact (DFunLike.congr_fun (congrArg Emb1.map
        (extendEmb_inclCubes h (fun i => (M i).2) S₂ e₂ i)) p).symm
  · cases β
    · rfl
    · exact congrArg (fun x => (1 : GLn n) * x) (DFunLike.congr_fun (congrArg Emb1.path
        (extendEmb_inclCubes h (fun i => (M i).2) S₂ e₂ i)) q).symm

end Functor

end FieldTheoryResults.DefectTriple

end

/-
Morphisms of families of unions of cubes that are bijective on cubes.
-/
import Canon.Lemmas.ChainFactorization.CubeUnions
import Canon.Lemmas.InfinityCat.CoherentFullCoCartesian
import Canon.Lemmas.FactorizationHomology.CubeFamiliesMonoidal
import Canon.Lemmas.FieldTheoryResults.DefectTriple.HalfCubes
import Canon.Lemmas.FieldTheoryResults.DefectTriple.JoinedEdges

/-!
# Families of unions of cubes: coCartesian morphisms are bijective on cubes

A morphism of families of unions of cubes under which every cube of the target receives exactly
one cube is deformed, cube by cube, to a renaming of the cubes, so its edge of the operadic
nerve is coCartesian.  A coCartesian edge is such a renaming followed by a homotopy equivalence,
so conversely its morphism is bijective on cubes.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.cubeTarget`: the cube that receives a cube.
* `FieldTheoryResults.DefectTriple.isCoCartesianEdge_edge_iff_existsUnique`.
-/

open CategoryTheory Simplicial Opposite Topology FactorizationHomology InfinityCat
open InfinityCat.OperadicNerve ChainFactorization
open scoped unitInterval

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {n : ℕ} {X Y Z : CubeObj.Families n}

/-- The cubes of a family of unions of cubes. -/
abbrev Cubes (X : CubeObj.Families n) : Type :=
  Σ i : Fin X.1, Fin (X.2 i).down

/-- The cube to which a morphism sends a cube, if it keeps it. -/
def cubeTarget (F : X ⟶ Y) (p : Cubes X) : Option (Cubes Y) :=
  Sum.elim (fun _ => none) (fun q => some ⟨q.1, rectTarget q.2.1 p.2⟩) (F.1 p.1)

/-- The target of a cube, read off from the component of its member. -/
theorem cubeTarget_of_eq {F : X ⟶ Y} {i : Fin X.1} {j : Fin Y.1} {f : X.2 i ⟶ Y.2 j}
    (h : F.1 i = Sum.inr ⟨j, f⟩) (c : Fin (X.2 i).down) :
    cubeTarget F ⟨i, c⟩ = some ⟨j, rectTarget f.1 c⟩ := by
  simp [cubeTarget, h]

/-- A kept cube has a component. -/
theorem exists_component_of_cubeTarget {F : X ⟶ Y} {p : Cubes X} {q : Cubes Y}
    (h : cubeTarget F p = some q) :
    ∃ f : X.2 p.1 ⟶ Y.2 q.1, F.1 p.1 = Sum.inr ⟨q.1, f⟩ ∧ rectTarget f.1 p.2 = q.2 := by
  obtain ⟨i, c⟩ := p
  rcases hF : F.1 i with u | ⟨j, f⟩
  · simp [cubeTarget, hF] at h
  · rw [cubeTarget_of_eq hF c] at h
    cases h
    exact ⟨f, rfl, rfl⟩

/-- Every cube of an identity is its own target. -/
theorem cubeTarget_id (X : CubeObj.Families n) (p : Cubes X) : cubeTarget (𝟙 X) p = some p :=
  rfl

/-- The targets of a composite. -/
theorem cubeTarget_comp (F : X ⟶ Y) (G : Y ⟶ Z) (p : Cubes X) :
    cubeTarget (F ≫ G) p = (cubeTarget F p).bind (cubeTarget G) := by
  obtain ⟨i, c⟩ := p
  change Sum.elim _ _ (Fam.compComponent (F.1 i) G.1) = _
  rcases hF : F.1 i with u | ⟨j, f⟩
  · simp [cubeTarget, hF, Fam.compComponent]
  · rcases hG : G.1 j with u | ⟨m, g⟩
    · simp [cubeTarget, hF, hG, Fam.compComponent]
    · simp only [cubeTarget, hF, hG, Fam.compComponent, Sum.map_inr, Sigma.map,
        Sum.elim_inr, Option.bind_some, id_eq]
      exact congrArg (fun t => some (⟨m, t⟩ : Cubes Z)) (rectTarget_comp f.1 g.1 f.2 g.2 c)

/-- The target of a cube is locally constant. -/
theorem isLocallyConstant_cubeTarget (p : Cubes X) :
    IsLocallyConstant fun F : X ⟶ Y => cubeTarget F p := by
  have h : IsLocallyConstant fun c : Fam.Component X Y p.1 =>
      (Sum.elim (fun _ => none) (fun q => some ⟨q.1, rectTarget q.2.1 p.2⟩) c :
        Option (Cubes Y)) := fun s => by
    rw [isOpen_sum_iff, isOpen_sigma_iff]
    refine ⟨isOpen_discrete _, fun j => ?_⟩
    exact (isOpen_discrete (Set.ofPred fun t : Fin (Y.2 j).down => some (⟨j, t⟩ : Cubes Y) ∈ s)).preimage
      ((continuous_rectTarget p.2).comp continuous_subtype_val)
  exact h.comp_continuous ((continuous_apply p.1).comp continuous_subtype_val)

/-- Joined morphisms have the same targets. -/
theorem cubeTarget_eq_of_joined {F G : X ⟶ Y} (h : Joined F G) : cubeTarget F = cubeTarget G := by
  obtain ⟨γ⟩ := h
  funext p
  simpa using ((isLocallyConstant_cubeTarget p).comp_continuous
    γ.continuous).apply_eq_of_preconnectedSpace 0 1

/-! ### Moving the cubes without changing their targets -/

section Slide

variable {a b : CubeObj n}

/-- Distinct targets make an embedding for all coefficients. -/
theorem injective_rectMap_of_injective {k l : ℕ} {c' : Fin k → Fin l}
    (hc : Function.Injective c') (ρ : Fin k → RectMap n) :
    Function.Injective (rectMap c' ρ) := by
  rintro ⟨c, y⟩ ⟨e, z⟩ h
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  obtain rfl := hc h₁
  exact Prod.ext rfl (RectMap.apply_injective _ h₂)

open Classical in
/-- The embedding with the targets of `f` whose coefficients lie at time `t` between identities
and those of `f`, where the targets of `f` are distinct; `f` otherwise. -/
def slideEmb (f : a ⟶ b) (t : I) : a ⟶ b :=
  if h : Function.Injective (rectTarget f.1) then
    ⟨ofRectData (rectTarget f.1) (fun c => RectMap.lerp RectMap.one (rectPart f.1 f.2 c) t)
      (injective_rectMap_of_injective h _), isRect_ofRectData _ _ _⟩
  else f

/-- The points of a slid embedding. -/
theorem slideEmb_map {f : a ⟶ b} (h : Function.Injective (rectTarget f.1)) (t : I)
    (c : Fin a.down) (y : Cube n) :
    (slideEmb f t).1.map (c, y) =
      (rectTarget f.1 c, (RectMap.lerp RectMap.one (rectPart f.1 f.2 c) t).apply y) := by
  unfold slideEmb
  rw [dif_pos h]
  rfl

/-- At time one nothing has moved. -/
theorem slideEmb_one {f : a ⟶ b} (h : Function.Injective (rectTarget f.1)) :
    slideEmb f 1 = f := by
  refine Subtype.ext (Emb1.eq_of_isRect_of_map_eq (slideEmb f 1).2 f.2
    (ContinuousMap.ext fun p => ?_))
  obtain ⟨c, y⟩ := p
  rw [slideEmb_map h, RectMap.lerp_one, map_eq_rectPart f.1 f.2]

/-- Slid embeddings depend continuously on the time. -/
theorem continuous_slideEmb (f : a ⟶ b) : Continuous (slideEmb f) := by
  by_cases h : Function.Injective (rectTarget f.1)
  · have he : slideEmb f = fun t => ⟨ofRectData (rectTarget f.1)
        (fun c => RectMap.lerp RectMap.one (rectPart f.1 f.2 c) t)
        (injective_rectMap_of_injective h _), isRect_ofRectData _ _ _⟩ := funext fun t => dif_pos h
    rw [he]
    exact (continuous_ofRectData (fun _ => rectTarget f.1)
      (fun t c => RectMap.lerp RectMap.one (rectPart f.1 f.2 c) t) (fun _ => continuous_const)
      (fun _ => RectMap.continuous_lerp _ _) _).subtype_mk _
  · have he : slideEmb f = fun _ => f := funext fun t => dif_neg h
    rw [he]
    exact continuous_const

end Slide

/-- The targets of distinct cubes are distinct. -/
def InjectiveOnCubes (F : X ⟶ Y) : Prop :=
  ∀ p p' q, cubeTarget F p = some q → cubeTarget F p' = some q → p = p'

/-- The components of a morphism that is injective on cubes have injective targets. -/
theorem InjectiveOnCubes.injective_target {F : X ⟶ Y} (hF : InjectiveOnCubes F) {i : Fin X.1}
    {j : Fin Y.1} {f : X.2 i ⟶ Y.2 j} (h : F.1 i = Sum.inr ⟨j, f⟩) :
    Function.Injective (rectTarget f.1) := fun c c' hc =>
  eq_of_heq (Sigma.mk.inj (hF ⟨i, c⟩ ⟨i, c'⟩ _ (cubeTarget_of_eq h c)
    ((cubeTarget_of_eq h c').trans (by rw [hc])))).2

/-- A slid component comes from a component. -/
theorem exists_of_slide_eq_inr {F : X ⟶ Y} {t : I} {i : Fin X.1} {j : Fin Y.1}
    {g : X.2 i ⟶ Y.2 j}
    (h : (Sum.map id (Sigma.map id fun _ f => slideEmb f t) (F.1 i) : Fam.Component X Y i) =
      Sum.inr ⟨j, g⟩) :
    ∃ f, F.1 i = Sum.inr ⟨j, f⟩ ∧ g = slideEmb f t := by
  rcases hF : F.1 i with u | ⟨j', f⟩
  · rw [hF] at h
    exact absurd h Sum.inl_ne_inr
  · rw [hF] at h
    obtain ⟨rfl, hg⟩ := Sigma.mk.inj (Sum.inr.inj h)
    exact ⟨f, rfl, (eq_of_heq hg).symm⟩

/-- The morphism with slid components. -/
def slide (F : X ⟶ Y) (hF : InjectiveOnCubes F) (t : I) : X ⟶ Y :=
  ⟨fun i => Sum.map id (Sigma.map id fun _ f => slideEmb f t) (F.1 i),
    fun i j g _ => g.1.injective_map, fun i i' j g g' hii' hg hg' => by
      obtain ⟨f, hf, rfl⟩ := exists_of_slide_eq_inr hg
      obtain ⟨f', hf', rfl⟩ := exists_of_slide_eq_inr hg'
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨⟨c, y⟩, rfl⟩ ⟨⟨c', y'⟩, he⟩
      have hc : rectTarget f'.1 c' = rectTarget f.1 c := (Prod.mk.inj
        (((slideEmb_map (hF.injective_target hf') t c' y').symm.trans he).trans
          (slideEmb_map (hF.injective_target hf) t c y))).1
      exact hii' (congrArg Sigma.fst (hF ⟨i, c⟩ ⟨i', c'⟩ _ (cubeTarget_of_eq hf c)
        ((cubeTarget_of_eq hf' c').trans (by rw [hc]))))⟩

/-- Slid morphisms are joined to the morphism. -/
theorem joined_slide (F : X ⟶ Y) (hF : InjectiveOnCubes F) : Joined (slide F hF 0) F := by
  refine ⟨⟨⟨slide F hF, ?_⟩, rfl, ?_⟩⟩
  · refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    rcases hFi : F.1 i with u | ⟨j, f⟩
    · exact continuous_const
    · exact continuous_inr.comp (continuous_sigmaMk.comp (continuous_slideEmb f))
  · refine Subtype.ext (funext fun i => ?_)
    change Sum.map id _ (F.1 i) = F.1 i
    rcases hFi : F.1 i with u | ⟨j, f⟩
    · rfl
    · exact congrArg (fun g => (Sum.inr ⟨j, g⟩ : Fam.Component X Y i))
        (slideEmb_one (hF.injective_target hFi))

/-- **A morphism under which every cube of the target receives exactly one cube gives a
coCartesian edge.** -/
theorem isCoCartesianEdge_edge_of_existsUnique (F : X ⟶ Y)
    (h : ∀ q, ∃! p, cubeTarget F p = some q) :
    IsCoCartesianEdge (proj (CubeObj.points n) (CubeObj.continuous_comp (n := n))) (edge F) := by
  have hF : InjectiveOnCubes F := fun p p' q hp hp' => (h q).unique hp hp'
  refine isCoCartesianEdge_edge_of_joined (fun j inc hinc => ?_) (joined_slide F hF)
  let ι := {i : Fin X.1 // Fam.Hom.index (slide F hF 0) i = some j}
  have hex : ∀ i : ι, ∃ f, F.1 i.1 = Sum.inr ⟨j, f⟩ ∧ inc i = slideEmb f 0 := fun i =>
    exists_of_slide_eq_inr (hinc i)
  choose f hf hfi using hex
  let e₀ : (Σ i : ι, Fin (X.2 i.1).down) → Fin (Y.2 j).down := fun p => rectTarget (f p.1).1 p.2
  have he₀ : Function.Bijective e₀ := by
    refine ⟨fun p p' hp => ?_, fun c => ?_⟩
    · obtain ⟨⟨i, hi⟩, c⟩ := p
      obtain ⟨⟨i', hi'⟩, c'⟩ := p'
      have hq : cubeTarget F ⟨i', c'⟩ = some ⟨j, e₀ ⟨⟨i, hi⟩, c⟩⟩ := by
        rw [cubeTarget_of_eq (hf ⟨i', hi'⟩) c', hp]
      obtain ⟨rfl, hc⟩ := Sigma.mk.inj (hF ⟨i, c⟩ ⟨i', c'⟩ _
        (cubeTarget_of_eq (hf ⟨i, hi⟩) c) hq)
      rw [eq_of_heq hc]
    · obtain ⟨⟨i, c'⟩, hp, -⟩ := h ⟨j, c⟩
      obtain ⟨g, hg, hgc⟩ := exists_component_of_cubeTarget hp
      have hi : Fam.Hom.index (slide F hF 0) i = some j := by
        refine Fam.Hom.index_of_eq_inr (slide F hF 0) (f := slideEmb g 0) ?_
        change (Sum.map id (Sigma.map id fun _ f => slideEmb f 0) (F.1 i) :
          Fam.Component X Y i) = _
        rw [hg]
        rfl
      refine ⟨⟨⟨i, hi⟩, c'⟩, ?_⟩
      have hgf : f ⟨i, hi⟩ = g :=
        eq_of_heq (Sigma.mk.inj (Sum.inr.inj ((hf ⟨i, hi⟩).symm.trans hg))).2
      change rectTarget (f ⟨i, hi⟩).1 c' = c
      rw [hgf]
      exact hgc
  let e := Equiv.ofBijective e₀ he₀
  have hinc' : inc = fun i => ⟨Emb1.inclCubes e i, Emb1.isRect_inclCubes e i⟩ := funext fun i => by
    refine Subtype.ext (Emb1.eq_of_isRect_of_map_eq (inc i).2 (Emb1.isRect_inclCubes e i)
      (ContinuousMap.ext fun p => ?_))
    obtain ⟨c, y⟩ := p
    rw [hfi, slideEmb_map (hF.injective_target (hf i)), RectMap.lerp_zero, RectMap.apply_one,
      Emb1.inclCubes_map_apply]
    rfl
  rw [hinc']
  exact isDisjointUnion_cubeObj _ (Y.2 j) e

/-- A morphism with a homotopy inverse is bijective on cubes. -/
theorem existsUnique_cubeTarget_of_homotopyInverse {g : X ⟶ Y} {g' : Y ⟶ X}
    (h₁ : Joined (𝟙 X) (g ≫ g')) (h₂ : Joined (𝟙 Y) (g' ≫ g)) (q : Cubes Y) :
    ∃! p, cubeTarget g p = some q := by
  have k₁ : ∀ p, (cubeTarget g p).bind (cubeTarget g') = some p := fun p =>
    (cubeTarget_comp g g' p).symm.trans ((congrFun (cubeTarget_eq_of_joined h₁) p).symm.trans
      (cubeTarget_id X p))
  obtain ⟨p, hp, hpq⟩ := Option.bind_eq_some_iff.1 ((cubeTarget_comp g' g q).symm.trans
    ((congrFun (cubeTarget_eq_of_joined h₂) q).symm.trans (cubeTarget_id Y q)))
  refine ⟨p, hpq, fun p' hp' => ?_⟩
  have := k₁ p'
  rw [hp'] at this
  exact Option.some.inj (this.symm.trans hp)

/-- **A morphism of families of unions of cubes gives a coCartesian edge exactly when every cube
of its target receives exactly one cube.** -/
theorem isCoCartesianEdge_edge_iff_existsUnique (F : X ⟶ Y) :
    IsCoCartesianEdge (proj (CubeObj.points n) (CubeObj.continuous_comp (n := n))) (edge F) ↔
      ∀ q, ∃! p, cubeTarget F p = some q := by
  refine ⟨fun hF => ?_, isCoCartesianEdge_edge_of_existsUnique F⟩
  let M : ∀ j, {i : Fin X.1 // Fam.Hom.index F i = some j} → CubeObj n := fun _ i => X.2 i.1
  let S : Fin Y.1 → CubeObj n := fun j => ULift.up (Nat.card (Σ i, Fin (M j i).down))
  let e : ∀ j, (Σ i, Fin (M j i).down) ≃ Fin (S j).down := fun j => Finite.equivFin _
  let inc : ∀ j i, M j i ⟶ S j :=
    fun j i => ⟨Emb1.inclCubes (e j) i, Emb1.isRect_inclCubes (e j) i⟩
  have hu := fun j => isDisjointUnion_cubeObj (M j) (S j) (e j)
  let F₀ := Fam.pushHom X (Fam.Hom.index F) S inc hu
  let hC := CubeObj.continuous_comp (n := n)
  let G := Fam.indexFunctor (CubeObj.points n) hC
  have : ∀ A B : CubeObj.Families n, SSet.KanComplex (SimplicialCategory.sHom A B) := fun A B =>
    inferInstanceAs (SSet.KanComplex (TopCat.toSSet.obj (TopCat.of (A ⟶ B))))
  have hFA : edge F ∈ (InfinityCat.fullSubcomplex
      (OperadicNerve (CubeObj.points n) hC) Set.univ).obj (op ⦋1⦌) := fun _ => Set.mem_univ _
  obtain ⟨g, g', γ₁, γ₂, hg, h₁, h₁', h₂, h₂'⟩ :=
    CoherentNerve.exists_homotopyInverse_of_isCoCartesianEdge_fullSubcomplex G
      (Fam.isConstantOnEdges_indexFunctor _ hC) (proj (CubeObj.points n) hC) (fun _ _ => rfl)
      Set.univ F₀ (Fam.isStrictlyCoCartesian_pushHom X _ S inc hu) F (𝟙 _) (𝟙 _)
      (Category.id_comp _) (Category.id_comp _)
      ((Category.comp_id _).trans (Fam.index_pushHom X _ S inc hu))
      (fun _ => Set.mem_univ _) hFA (isCoCartesianEdge_fullSubcomplex_ι_comp _ _ _ hF)
  rw [Fam.homEquiv'_eq] at h₁ h₁' h₂ h₂'
  have j₁ : Joined (𝟙 _) (g ≫ g') := (exists_edge_toSSet_iff_joined _ _ _).1 ⟨γ₁, h₁, h₁'⟩
  have j₂ : Joined (𝟙 _) (g' ≫ g) := (exists_edge_toSSet_iff_joined _ _ _).1 ⟨γ₂, h₂, h₂'⟩
  intro q
  have hcomp : cubeTarget F = fun p => (cubeTarget F₀ p).bind (cubeTarget g) :=
    (congrArg cubeTarget hg.symm).trans (funext (cubeTarget_comp F₀ g))
  obtain ⟨r, hr, hru⟩ := existsUnique_cubeTarget_of_homotopyInverse j₁ j₂ q
  have hincl : ∀ j (i : {i : Fin X.1 // Fam.Hom.index F i = some j}) (c : Fin (X.2 i.1).down),
      cubeTarget F₀ ⟨i.1, c⟩ = some ⟨j, e j ⟨i, c⟩⟩ := fun j i c =>
    cubeTarget_of_eq (Fam.pushHom_apply_of_eq_some X _ S inc hu i.2) c
  obtain ⟨j, c⟩ := r
  obtain ⟨⟨i, c'⟩, rfl⟩ := (e j).surjective c
  refine ⟨⟨i.1, c'⟩, ?_, fun p hp => ?_⟩
  · show cubeTarget F ⟨i.1, c'⟩ = some q
    rw [congrFun hcomp, hincl j i c']
    exact hr
  · replace hp : cubeTarget F p = some q := hp
    rw [congrFun hcomp] at hp
    obtain ⟨r', hr', hrq⟩ := Option.bind_eq_some_iff.1 hp
    obtain rfl := hru r' hrq
    obtain ⟨f, hf, hfc⟩ := exists_component_of_cubeTarget hr'
    obtain ⟨a, b⟩ := p
    have ha : Fam.Hom.index F a = some j :=
      (congrFun (Fam.index_pushHom X _ S inc hu) a).symm.trans (Fam.Hom.index_of_eq_inr F₀ hf)
    have hb := hincl j ⟨a, ha⟩ b
    rw [hr'] at hb
    obtain ⟨-, hb'⟩ := Sigma.mk.inj (Option.some.inj hb)
    cases (e j).injective (eq_of_heq hb')
    rfl

end FieldTheoryResults.DefectTriple

end

/-
Left modules times cubes as unions of tubes and collars.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.ModuleCubesEdges
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Tube.CollarUnions
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Tube.UnionIsos

/-!
# Left modules times cubes as tubes and collars

The intervals of left module colours times cubes, read as tubes and collars, give a map of two
variables to the formal unions of pieces over the smash product of pointed finite sets.  It sends
coCartesian pairs to coCartesian edges: such a pair is bijective on half open cubes and keeps
which of them are half open, so after sliding the cubes it renames tubes and collars.

See more: Ayala–Francis–Tanaka, *Factorization homology of stratified spaces*, Proposition 4.8.

## Main results

* `FieldTheoryResults.DefectTriple.isCoCartesianEdge_collarUnions`: renamings up to sliding.
* `FieldTheoryResults.DefectTriple.exists_moduleCubesCollars`: the map of two variables.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory Topology SSet InfinityCat
open InfinityCat.OperadicNerve ChainFactorization FactorizationHomology
open scoped unitInterval

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {d n : ℕ}

/-! ### Sliding the half open cubes -/

section Slide

variable {a b : HalfCubes d}

open Classical in
/-- The embedding with the targets of `f` at time `t` between identities and `f`, where the
targets are distinct; `f` otherwise. -/
def slideHalf (f : a ⟶ b) (t : I) : a ⟶ b :=
  if h : Function.Injective (HalfCubes.target f) then
    HalfCubes.ofData a b (HalfCubes.target f)
      (fun c => RectMap.lerp RectMap.one (HalfCubes.part f c) t)
      (injective_rectMap_of_injective h _) fun c hc => ⟨HalfCubes.marked_target f hc, by
        have e := HalfCubes.part_end f hc
        change (1 - (t : ℝ)) * 1 + t * (HalfCubes.part f c).scale 0 +
          ((1 - (t : ℝ)) * 0 + t * (HalfCubes.part f c).shift 0) = 1
        linear_combination (t : ℝ) * e⟩
  else f

/-- The targets and the coefficients of a slid embedding. -/
theorem slideHalf_spec {f : a ⟶ b} (h : Function.Injective (HalfCubes.target f)) (t : I)
    (c : Fin a.card) : HalfCubes.target (slideHalf f t) c = HalfCubes.target f c ∧
      HalfCubes.part (slideHalf f t) c = RectMap.lerp RectMap.one (HalfCubes.part f c) t := by
  unfold slideHalf
  rw [dif_pos h]
  exact ⟨HalfCubes.target_ofData a b _ _ _ _ c, HalfCubes.part_ofData a b _ _ _ _ c⟩

/-- At time one nothing has moved. -/
theorem slideHalf_one {f : a ⟶ b} (h : Function.Injective (HalfCubes.target f)) :
    slideHalf f 1 = f :=
  HalfCubes.hom_ext (fun c => (slideHalf_spec h 1 c).1)
    fun c => (slideHalf_spec h 1 c).2.trans (RectMap.lerp_one _ _)

/-- Slid embeddings depend continuously on the time. -/
theorem continuous_slideHalf (f : a ⟶ b) : Continuous (slideHalf f) := by
  by_cases h : Function.Injective (HalfCubes.target f)
  · have he : slideHalf f = fun t => HalfCubes.ofData a b (HalfCubes.target f)
        (fun c => RectMap.lerp RectMap.one (HalfCubes.part f c) t)
        (injective_rectMap_of_injective h _) fun c hc => ⟨HalfCubes.marked_target f hc, by
          rw [← (slideHalf_spec h t c).2]
          exact HalfCubes.part_end (slideHalf f t) hc⟩ := funext fun t => dif_pos h
    rw [he]
    exact HalfCubes.continuous_ofData a b _ _ (fun _ => RectMap.continuous_lerp _ _) _ _
  · have he : slideHalf f = fun _ => f := funext fun t => dif_neg h
    rw [he]
    exact continuous_const

end Slide

/-- The families of unions of half open cubes. -/
abbrev HalfFamilies (d : ℕ) : Type 1 :=
  OperadicNerve.Fam (HalfCubes.points d) (HalfCubes.continuous_comp (d := d))

variable {X Y : HalfFamilies d}

/-- Whether a cube of a family is half open. -/
def halfMark (X : HalfFamilies d) (p : Cubes ((forgetFamilies d).obj X)) : Bool :=
  (X.2 p.1).marked p.2

/-- The component of a forgotten morphism. -/
theorem forget_component {F : X ⟶ Y} {i : Fin X.1} {j : Fin Y.1} {f : X.2 i ⟶ Y.2 j}
    (h : F.1 i = Sum.inr ⟨j, f⟩) :
    ((forgetFamilies d).map F).1 i = Sum.inr ⟨j, (HalfCubes.forget d).map f⟩ := by
  change componentMap (HalfCubes.forget d) (F.1 i) = _
  rw [h]
  rfl

/-- The target of a cube under a forgotten morphism. -/
theorem cubeTarget_forget {F : X ⟶ Y} {i : Fin X.1} {j : Fin Y.1} {f : X.2 i ⟶ Y.2 j}
    (h : F.1 i = Sum.inr ⟨j, f⟩) (c : Fin (X.2 i).card) :
    cubeTarget ((forgetFamilies d).map F) ⟨i, c⟩ = some ⟨j, HalfCubes.target f c⟩ :=
  cubeTarget_of_eq (forget_component h) c

/-- A component of a morphism that is injective on cubes has distinct targets. -/
theorem injective_target_of_injectiveOnCubes {F : X ⟶ Y}
    (hF : InjectiveOnCubes ((forgetFamilies d).map F)) {i : Fin X.1} {j : Fin Y.1}
    {f : X.2 i ⟶ Y.2 j} (h : F.1 i = Sum.inr ⟨j, f⟩) :
    Function.Injective (HalfCubes.target f) :=
  hF.injective_target (forget_component h)

/-- A slid component comes from a component. -/
theorem exists_of_slideHalf_eq_inr {F : X ⟶ Y} {t : I} {i : Fin X.1} {j : Fin Y.1}
    {g : X.2 i ⟶ Y.2 j}
    (h : (Sum.map id (Sigma.map id fun _ f => slideHalf f t) (F.1 i) : Fam.Component X Y i) =
      Sum.inr ⟨j, g⟩) :
    ∃ f, F.1 i = Sum.inr ⟨j, f⟩ ∧ g = slideHalf f t := by
  rcases hF : F.1 i with u | ⟨j', f⟩
  · rw [hF] at h
    exact absurd h Sum.inl_ne_inr
  · rw [hF] at h
    obtain ⟨rfl, hg⟩ := Sigma.mk.inj (Sum.inr.inj h)
    exact ⟨f, rfl, (eq_of_heq hg).symm⟩

/-- The morphism with slid components. -/
def slideFamilies (F : X ⟶ Y) (hF : InjectiveOnCubes ((forgetFamilies d).map F)) (t : I) :
    X ⟶ Y :=
  ⟨fun i => Sum.map id (Sigma.map id fun _ f => slideHalf f t) (F.1 i),
    fun i j g _ => g.1.injective_map, fun i i' j g g' hii' hg hg' => by
      obtain ⟨f, hf, rfl⟩ := exists_of_slideHalf_eq_inr hg
      obtain ⟨f', hf', rfl⟩ := exists_of_slideHalf_eq_inr hg'
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨⟨c, y⟩, rfl⟩ ⟨⟨c', y'⟩, he⟩
      have hc : HalfCubes.target f' c' = HalfCubes.target f c := by
        have he' := (HalfCubes.map_points (slideHalf f' t) c' y').symm.trans
          (he.trans (HalfCubes.map_points (slideHalf f t) c y))
        rw [(slideHalf_spec (injective_target_of_injectiveOnCubes hF hf') t c').1,
          (slideHalf_spec (injective_target_of_injectiveOnCubes hF hf) t c).1] at he'
        exact (Prod.mk.inj he').1
      exact hii' (congrArg Sigma.fst (hF ⟨i, c⟩ ⟨i', c'⟩ _ (cubeTarget_forget hf c)
        ((cubeTarget_forget hf' c').trans (by rw [hc]))))⟩

/-- Slid morphisms are joined to the morphism. -/
theorem joined_slideFamilies (F : X ⟶ Y) (hF : InjectiveOnCubes ((forgetFamilies d).map F)) :
    Joined (slideFamilies F hF 0) F := by
  refine ⟨⟨⟨slideFamilies F hF, ?_⟩, rfl, ?_⟩⟩
  · refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    rcases hFi : F.1 i with u | ⟨j, f⟩
    · exact continuous_const
    · exact continuous_inr.comp (continuous_sigmaMk.comp (continuous_slideHalf f))
  · refine Subtype.ext (funext fun i => ?_)
    change Sum.map id _ (F.1 i) = F.1 i
    rcases hFi : F.1 i with u | ⟨j, f⟩
    · rfl
    · exact congrArg (fun g => (Sum.inr ⟨j, g⟩ : Fam.Component X Y i))
        (slideHalf_one (injective_target_of_injectiveOnCubes hF hFi))

/-! ### Renamings give coCartesian edges -/

/-- The embedding of pieces of the identity between pieces of one kind is invertible. -/
theorem isIso_atomHom (h : d < n) {m m' : Bool} (hm : m' = m) (ρ : AtomMap d m m')
    (hρ : ρ.1 = RectMap.one) : IsIso (atomHom h m m' ρ) := by
  subst hm
  rw [atomHom_one h _ ρ hρ]
  infer_instance

/-- The families of formal unions of pieces with a marked subset. -/
abbrev defectFamilies (h : d < n) :
    HalfFamilies d ⥤ OperadicNerve.Fam (FormalUnion.points (DefectPiece.points d n))
      (FormalUnion.continuous_comp DefectPiece.continuous_comp) :=
  familyFunctor (keepsDisjoint_collarUnions h)

/-- **A morphism of families of half open cubes that is bijective on cubes and keeps their kinds
gives a coCartesian edge of tubes and collars.** -/
theorem isCoCartesianEdge_collarUnions (h : d < n) (F : X ⟶ Y)
    (hb : ∀ q, ∃! p, cubeTarget ((forgetFamilies d).map F) p = some q)
    (hm : ∀ p q, cubeTarget ((forgetFamilies d).map F) p = some q → halfMark Y q = halfMark X p) :
    IsCoCartesianEdge (proj (FormalUnion.points (DefectPiece.points d n))
      (FormalUnion.continuous_comp DefectPiece.continuous_comp))
      (edge ((defectFamilies h).map F)) := by
  have hF : InjectiveOnCubes ((forgetFamilies d).map F) := fun p p' q hp hp' => (hb q).unique hp hp'
  let F₀ := slideFamilies F hF 0
  refine isCoCartesianEdge_edge_of_joined (F₀ := (defectFamilies h).map F₀) (fun j inc hinc => ?_)
    ((joined_slideFamilies F hF).map (continuous_familyFunctor_map _
      (continuous_collarUnions_map h) X Y))
  let ι := {i : Fin X.1 // Fam.Hom.index ((defectFamilies h).map F₀) i = some j}
  have hex : ∀ i : ι, ∃ f, F.1 i.1 = Sum.inr ⟨j, f⟩ ∧
      inc i = (collarUnions h).map (slideHalf f 0) := fun i => by
    obtain ⟨g, hg, hgi⟩ := exists_of_componentMap_eq_inr (hinc i)
    obtain ⟨f, hf, rfl⟩ := exists_of_slideHalf_eq_inr hg
    exact ⟨f, hf, hgi.symm⟩
  choose f hf hfi using hex
  have hinc' : inc = fun i => (collarUnions h).map (slideHalf (f i) 0) := funext hfi
  subst hinc'
  have hspec : ∀ (i : ι) (c : Fin (X.2 i.1).card),
      HalfCubes.target (slideHalf (f i) 0) c = HalfCubes.target (f i) c ∧
        HalfCubes.part (slideHalf (f i) 0) c = RectMap.one := fun i c =>
    have hi := injective_target_of_injectiveOnCubes hF (hf i)
    ⟨(slideHalf_spec hi 0 c).1, (slideHalf_spec hi 0 c).2.trans (RectMap.lerp_zero _ _)⟩
  refine FormalUnion.isDisjointUnion_of_bijective DefectPiece.continuous_comp _ ⟨?_, ?_⟩
    fun i c => ?_
  · rintro ⟨⟨i, hi⟩, c⟩ ⟨⟨i', hi'⟩, c'⟩ hcc
    have e : HalfCubes.target (f ⟨i, hi⟩) c = HalfCubes.target (f ⟨i', hi'⟩) c' :=
      (hspec ⟨i, hi⟩ c).1.symm.trans (hcc.trans (hspec ⟨i', hi'⟩ c').1)
    obtain ⟨rfl, hc⟩ := Sigma.mk.inj (hF ⟨i, c⟩ ⟨i', c'⟩ _ (cubeTarget_forget (hf ⟨i, hi⟩) c)
      ((cubeTarget_forget (hf ⟨i', hi'⟩) c').trans (by rw [e])))
    exact congrArg (Sigma.mk (⟨i, hi⟩ : ι)) (eq_of_heq hc)
  · intro c
    obtain ⟨⟨i, c'⟩, hp, -⟩ := hb ⟨j, c⟩
    rcases hFi : F.1 i with u | ⟨j', g⟩
    · rw [cubeTarget, show ((forgetFamilies d).map F).1 i = componentMap (HalfCubes.forget d)
        (F.1 i) from rfl, hFi] at hp
      exact absurd hp (Option.some_ne_none _).symm
    · obtain ⟨rfl, hc⟩ := Sigma.mk.inj (Option.some.inj ((cubeTarget_forget hFi c').symm.trans hp))
      have hi : Fam.Hom.index ((defectFamilies h).map F₀) i = some j' := by
        rw [index_familyFunctor_map]
        refine Fam.Hom.index_of_eq_inr F₀ (f := slideHalf g 0) ?_
        change (Sum.map id (Sigma.map id fun _ f => slideHalf f 0) (F.1 i) :
          Fam.Component X Y i) = _
        rw [hFi]
        rfl
      refine ⟨⟨⟨i, hi⟩, c'⟩, (hspec ⟨i, hi⟩ c').1.trans ?_⟩
      have hgf : f ⟨i, hi⟩ = g :=
        eq_of_heq (Sigma.mk.inj (Sum.inr.inj ((hf ⟨i, hi⟩).symm.trans hFi))).2
      rw [hgf]
      exact eq_of_heq hc
  · have hk : (Y.2 j).marked (HalfCubes.target (slideHalf (f i) 0) c) =
        (X.2 i.1).marked c := by
      rw [(hspec i c).1]
      exact hm ⟨i.1, c⟩ ⟨j, _⟩ (cubeTarget_forget (hf i) c)
    exact isIso_atomHom h hk (atomPart (slideHalf (f i) 0) c) (hspec i c).2

/-- A lift of a coCartesian morphism of module colours keeps which intervals are half open. -/
theorem marked_pointTarget {A B : ModuleFamily.{1}} (f : A ⟶ B)
    (hf : IsCoCartesianEdge moduleEnvelope (ComposableArrows.mk₁ f))
    {F : HalfIntervals.intervals A ⟶ HalfIntervals.intervals B}
    (hF : HalfIntervals.pointTarget F = HalfIntervals.pointTarget (HalfIntervals.slots f))
    {p : HalfIntervals.Pts (HalfIntervals.intervals A)}
    {t : HalfIntervals.Pts (HalfIntervals.intervals B)}
    (hp : HalfIntervals.pointTarget F p = some t) :
    ((HalfIntervals.intervals B).2 t.1).marked t.2 =
      ((HalfIntervals.intervals A).2 p.1).marked p.2 := by
  rw [hF] at hp
  have hmap : f.1.1.map (HalfIntervals.ptsEquiv A p) = some (HalfIntervals.ptsEquiv B t) := by
    have h := (HalfIntervals.represents_slots f).2.1 p
    rw [hp, Option.map_some] at h
    exact h.symm
  refine Bool.eq_iff_iff.2 ?_
  rw [HalfIntervals.marked_iff, HalfIntervals.marked_iff]
  refine ⟨fun ht => ?_, fun hs => f.1.1.mem_of_map_eq hs hmap⟩
  obtain ⟨l, s, hl, hs, -⟩ := f.1.1.exists_fibre_eq ht
  obtain ⟨ι, hι⟩ := exists_fibre_singleton f hf
  have ha := hι (HalfIntervals.ptsEquiv B t)
  have hmem := (f.1.1.mem_fibre _ _).2 hmap
  rw [ha, List.mem_singleton] at hmem
  have hs' : s ∈ f.1.1.fibre (HalfIntervals.ptsEquiv B t) := by simp [hl]
  rw [ha, List.mem_singleton] at hs'
  rwa [hmem, ← hs']

/-- **Left modules times cubes as tubes and collars**: a map over the smash product of pointed
finite sets, built on any lift of the classes of operations, that sends coCartesian pairs to
coCartesian edges. -/
theorem exists_moduleCubesCollars (h : d < n) :
    ∃ (Λ : nerve ModuleFamily.{1} ⟶
        OperadicNerve (HalfCubes.points 0) (HalfCubes.continuous_comp (d := 0)))
      (P : nerve ModuleFamily.{1} ⊗ (cubeFamilies.{1} d : SSet.{1}) ⟶
        OperadicNerve (FormalUnion.points (DefectPiece.points d n))
          (FormalUnion.continuous_comp DefectPiece.continuous_comp)),
      Λ ≫ HalfIntervals.toClasses = nerveMap HalfIntervals.intervalClasses ∧
      P = (Λ ⊗ₘ (cubesAsNerve d).hom) ≫
        (intervalCubes d).nerveProd (hE := HalfCubes.continuous_comp (d := d)) ≫
          operadicNerveMap (keepsDisjoint_collarUnions h) (continuous_collarUnions_map h) ∧
      P ≫ proj _ _ = smashProj moduleEnvelope.{1} (cubeFamilies.proj.{1} d) ∧
      ∀ (e : (nerve ModuleFamily.{1}) _⦋1⦌) (e' : (cubeFamilies.{1} d : SSet.{1}) _⦋1⦌),
        IsCoCartesianEdge moduleEnvelope e → IsCoCartesianEdge (cubeFamilies.proj.{1} d) e' →
        IsCoCartesianEdge (proj (FormalUnion.points (DefectPiece.points d n))
          (FormalUnion.continuous_comp DefectPiece.continuous_comp))
          (P.app (op ⦋1⦌) (e, e')) := by
  obtain ⟨Λ, M, hΛ, rfl, hM⟩ := exists_moduleCubes d
  refine ⟨Λ, _, hΛ, rfl, ?_, fun e e' he he' => ?_⟩
  · rw [Category.assoc, Category.assoc, operadicNerveMap_comp_proj, ← Category.assoc, hM]
  obtain ⟨A, B, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨F, hF, hFf⟩ := exists_edge_of_lift hΛ f
  obtain ⟨Z, Z', G, hG⟩ := exists_edge_eq ((cubesAsNerve d).hom.app (op ⦋1⦌) e')
  have hG' : IsCoCartesianEdge (proj (CubeObj.points d) (CubeObj.continuous_comp (n := d)))
      (edge G) := by
    rw [← hG]
    exact (isSymMonFunctor_iso_over (cubesAsNerve d).toIso (cubesAsNerve d).hom_comp).2 e' he'
  refine (congrArg (IsCoCartesianEdge (proj (FormalUnion.points (DefectPiece.points d n))
    (FormalUnion.continuous_comp DefectPiece.continuous_comp))) ?_).mpr
    (isCoCartesianEdge_collarUnions h ((intervalCubes d).famHom F G)
      (existsUnique_cubeTarget_famHom F G (existsUnique_pointTarget f he hFf.2.1)
        ((isCoCartesianEdge_edge_iff_existsUnique G).1 hG'))
      fun p q hpq => ?_)
  · change (operadicNerveMap _ _).app _ ((intervalCubes d).nerveProd.app (op ⦋1⦌)
      (Λ.app _ (ComposableArrows.mk₁ f), (cubesAsNerve d).hom.app _ e')) = _
    rw [hF, hG, PairingData.nerveProd_app_edge]
    exact operadicNerveMap_app_edge _ _ _
  · have hs := (splitCube_cubeTarget F G p).symm.trans (congrArg (Option.map _) hpq)
    obtain ⟨t, ht, htc⟩ := Option.bind_eq_some_iff.1 hs
    obtain ⟨r, -, hrq⟩ := Option.map_eq_some_iff.1 htc
    obtain rfl : t = (splitCube _ _ q).1 := congrArg Prod.fst hrq
    exact marked_pointTarget f he hFf.2.1 ht

end FieldTheoryResults.DefectTriple

end

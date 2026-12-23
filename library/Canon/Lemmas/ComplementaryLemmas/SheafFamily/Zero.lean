import Canon.Lemmas.ComplementaryLemmas.SheafFamily.Stacks
import Canon.Lemmas.FurtherTheory.InfinityCat.AdjointGeneration
import Canon.Lemmas.InfinityCat.StableSections.ZeroDetection

/-!
# Zero sheaves on stacks

A sheaf on an algebraic stack is zero if its pullbacks to the members of a covering by smooth affine
charts are zero.

## Main results

* `ComplementaryLemmas.isZero_of_forall_isZero_upperShriek`
* `ComplementaryLemmas.isZero_of_smooth_cover`
-/

universe w v u

open AlgebraicGeometry CategoryTheory Limits Opposite Simplicial SSet InfinityCat SatakeTheory
  MicrolocalSheafTheory SheavesOnStack

noncomputable section

namespace ComplementaryLemmas

variable {k : Type u} [Field k] {P : MicrolocalSheafTheory.{w, v, u} k} [E : SheafFamily P]

section Family

variable {J : Type (u + 1)} [Category.{u} J] (F : J ⥤ AffineOver k)

variable (P) in
/-- Pullback of sheaves keeps zero objects. -/
theorem exists_isAssociatedFunctor_zero {s t : (nerve (AffineOver k)ᵒᵖ : SSet.{u + 1}) _⦋0⦌}
    (f : Edge s t) : ∃ F, IsAssociatedFunctor E.proj f F ∧
      ∀ v, IsZeroVertex (fibre E.proj s : SSet.{u + 1}) v →
        IsZeroVertex (fibre E.proj t : SSet.{u + 1}) (F.app _ v) := by
  obtain ⟨S, rfl⟩ := nerveEquiv.symm.surjective s
  obtain ⟨T, rfl⟩ := nerveEquiv.symm.surjective t
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective f
  obtain ⟨F, hF, hr⟩ := exists_preservesSmallColimits P f.unop
  have := (E.isStable S.unop).quasicategory
  have := (E.isStable T.unop).quasicategory
  exact ⟨F, hF, fun _ hx => isZeroVertex_app_of_preservesSmallColimits hr
    (E.isStable _).exists_zero hx⟩

/-- A compatible family of sheaves is zero if all its members are. -/
theorem isZeroVertex_familyLimit {x : (familyLimit E.proj F) _⦋0⦌}
    (h : ∀ j, IsZeroVertex _ ((familyLimit.eval E.proj F j).app _ x)) :
    IsZeroVertex (familyLimit E.proj F) x := by
  refine isZeroVertex_coCartesianSections_of_values E.isCoCartesianFibration (fun s => ?_)
    (isFibreZero_of_isCoCartesianEdge E.isCoCartesianFibration
      (exists_isAssociatedFunctor_zero P)) _ rfl fun c => ?_
  · obtain ⟨S, rfl⟩ := nerveEquiv.symm.surjective s
    exact (E.isStable S.unop).exists_zero
  · obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective c
    exact ⟨_, _, h j.unop, congrArg (fun φ => φ.app _ x) (familyLimit.eval_ι _ j.unop)⟩

/-- The members of a zero family of sheaves are zero. -/
theorem isZeroVertex_eval {x : (familyLimit E.proj F) _⦋0⦌}
    (h : IsZeroVertex (familyLimit E.proj F) x) (j : J) :
    IsZeroVertex _ ((familyLimit.eval E.proj F j).app _ x) :=
  have := (E.isStable (F.obj j)).quasicategory
  have := (isStableCategory_familyLimit P F).quasicategory
  isZeroVertex_app_of_preservesSmallColimits (familyLimit.preservesSmallColimits_eval F
    E.isCoCartesianFibration E.hasSmallColimits (exists_preservesSmallColimits P) j)
      (E.isStable _).exists_zero h

/-- In a compatible family, the sheaf on `i` is zero if there is a map from `i` to `j` and the sheaf
on `j` is zero. -/
theorem isZeroVertex_eval_of_hom {x : (familyLimit E.proj F) _⦋0⦌} {i j : J} (f : i ⟶ j)
    (h : IsZeroVertex _ ((familyLimit.eval E.proj F j).app _ x)) :
    IsZeroVertex _ ((familyLimit.eval E.proj F i).app _ x) := by
  have hv (i : J) : (coCartesianSectionsEval E.proj _ (nerveEquiv.symm (op i))).app _ x =
      ((familyLimit.eval E.proj F i).app _ x).1 :=
    (congrArg (fun φ => φ.app _ x) (familyLimit.eval_ι _ i)).symm
  have h₁ := isFibreZero_eval_of_edge (isFibreZero_of_isCoCartesianEdge E.isCoCartesianFibration
    (exists_isAssociatedFunctor_zero P)) x (nerve.edgeMk f.op) ⟨_, _, h, (hv j).symm⟩
  rw [hv] at h₁
  exact h₁.isZeroVertex

end Family

/-- An equivalence of stable ∞-categories detects zero objects. -/
theorem isZeroVertex_of_isEquivalence {C D : SSet.{u}} (hC : IsStableCategory C)
    (hD : IsStableCategory D) {F : C ⟶ D} (hF : IsEquivalence F) {x : C _⦋0⦌}
    (hx : IsZeroVertex D (F.app _ x)) : IsZeroVertex C x :=
  have := StableHomotopy.isEquivalence_map (hC := hC) (hD := hD) hF
  (FurtherTheory.isZeroVertex_iff_isZero hC).2 (IsZero.of_full_of_faithful_of_isZero
    (StableHomotopy.map hC hD F) (hoObj x) ((FurtherTheory.isZeroVertex_iff_isZero hD).1 hx))

/-- A compatible family of sheaves on the affine schemes over `S` is zero if it is zero on a smooth
covering of `S`. -/
theorem isZeroVertex_of_smooth_cover {S : AffineOver k}
    {x : (familyLimit E.proj (Over.forget S)) _⦋0⦌}
    (h : ∀ s : S.obj.left, ∃ (T : AffineOver k) (f : T ⟶ S), Smooth f.hom.left ∧
      s ∈ Set.range f.hom.left ∧
        IsZeroVertex _ ((familyLimit.eval E.proj (Over.forget S) (Over.mk f)).app _ x)) :
    IsZeroVertex (familyLimit E.proj (Over.forget S)) x := by
  let R : Sieve S :=
    { arrows := fun T f =>
        IsZeroVertex _ ((familyLimit.eval E.proj (Over.forget S) (Over.mk f)).app _ x)
      downward_closed := fun {T T'} f hf g =>
        isZeroVertex_eval_of_hom (Over.forget S) (Over.homMk g : Over.mk (g ≫ f) ⟶ Over.mk f) hf }
  refine isZeroVertex_of_isEquivalence (isStableCategory_familyLimit P _)
    (isStableCategory_familyLimit P _) (E.descent R fun s => ?_)
    (isZeroVertex_familyLimit _ fun j => ?_)
  · obtain ⟨T, f, hf, hs, h0⟩ := h s
    exact ⟨T, f, h0, hf, hs⟩
  · have h0 : IsZeroVertex _ ((familyLimit.eval E.proj (Over.forget S)
        ((ObjectProperty.ι fun f : Over S => R f.hom).obj j)).app _ x) := j.property
    rw [← familyLimit.restrict_eval] at h0
    exact h0

variable {𝒳 : ArtinStack (Spec (.of k))}

/-- The affine schemes over an affine chart, as affine charts. -/
def AffineChart.over (S : AffineChart 𝒳) : Over S.scheme ⥤ AffineChart 𝒳 where
  obj T := ⟨T.left, T.hom.hom ≫ S.map⟩
  map {T V} f := ⟨f.left, (T.hom.hom ≫ S.map).left ≫ 𝒳.unit, by
      rw [Category.assoc, 𝒳.unit_src]
      exact Category.comp_id _, by
      rw [Category.assoc, 𝒳.unit_tgt, ← Over.w f]
      exact (Category.comp_id _).trans (Category.assoc _ _ _)⟩
  map_id T := rfl
  map_comp {T V W} f g := AffineChart.Hom.ext rfl (StackPoint.lift_unit_comp 𝒳
    ((T.hom.hom ≫ S.map).left ≫ 𝒳.unit) (f.left.hom.left ≫ (V.hom.hom ≫ S.map).left ≫ 𝒳.unit) (by
      have h : (T.hom.hom ≫ S.map).left = f.left.hom.left ≫ (V.hom.hom ≫ S.map).left := by
        rw [← Over.w f]
        exact Category.assoc _ _ _
      rw [Category.assoc, reassoc_of% 𝒳.unit_tgt, h, Category.assoc]) _).symm

/-- A point of an affine chart `T` that is isomorphic to a point of a smooth affine chart `S` has a
smooth neighbourhood that maps to `S` over the stack. -/
theorem AffineChart.exists_smooth_neighbourhood (T S : AffineChart 𝒳) (hS : Smooth S.map.left)
    (t : T.scheme.obj.left) (r : 𝒳.arr) (hr : 𝒳.src r = T.map.left t)
    (hr' : 𝒳.tgt r ∈ Set.range S.map.left) :
    ∃ (V : AffineOver k) (f : V ⟶ T.scheme), Smooth f.hom.left ∧ t ∈ Set.range f.hom.left ∧
      Nonempty (T.over.obj (Over.mk f) ⟶ S) := by
  obtain ⟨s, hs⟩ := hr'
  obtain ⟨p, rfl, hp⟩ := Scheme.Pullback.exists_preimage_pullback t r hr.symm
  obtain ⟨q, rfl, hq⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := pullback.snd T.map.left 𝒳.src ≫ 𝒳.tgt) (g := S.map.left) p s
      (by rw [Scheme.Hom.comp_apply, hp, hs])
  obtain ⟨U, hU, hqU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := q) trivial
  have := 𝒳.smooth_src
  let a : U.toScheme ⟶ 𝒳.arr := (U.ι ≫ pullback.fst _ S.map.left) ≫ pullback.snd T.map.left 𝒳.src
  let b : U.toScheme ⟶ S.scheme.obj.left := U.ι ≫ pullback.snd _ S.map.left
  let c : U.toScheme ⟶ T.scheme.obj.left :=
    (U.ι ≫ pullback.fst _ S.map.left) ≫ pullback.fst T.map.left 𝒳.src
  have hc : Smooth c := inferInstance
  have hac : a ≫ 𝒳.src = c ≫ T.map.left := by simp only [a, c, Category.assoc, pullback.condition]
  have hab : a ≫ 𝒳.tgt = b ≫ S.map.left := by
    simp only [a, b, Category.assoc, ← pullback.condition]
  have hbc : b ≫ S.scheme.obj.hom = c ≫ T.scheme.obj.hom := by
    have hS' : S.map.left ≫ 𝒳.toBase = S.scheme.obj.hom := Over.w S.map
    have hT' : T.map.left ≫ 𝒳.toBase = T.scheme.obj.hom := Over.w T.map
    rw [← hS', ← hT', ← reassoc_of% hab, ← reassoc_of% hac, 𝒳.src_toBase]
  let V : AffineOver k := ⟨Over.mk (c ≫ T.scheme.obj.hom), hU⟩
  let f : V ⟶ T.scheme := ObjectProperty.homMk (Over.homMk c)
  let g : V ⟶ S.scheme := ObjectProperty.homMk (Over.homMk b hbc)
  exact ⟨V, f, hc, ⟨⟨q, hqU⟩, rfl⟩, ⟨⟨g, a, hac, hab⟩⟩⟩

theorem isZero_upperShriek_iff {x : (stackSheaves P 𝒳) _⦋0⦌} {S : Over (Spec (.of k))}
    [hS : IsAffine S.left] (f : S ⟶ ArtinStack.atlas 𝒳) :
    IsZero ((upperShriek (P := P) f).obj (hoObj x)) ↔ IsZeroVertex _
      ((familyLimit.eval E.proj (AffineChart.toAffine 𝒳) ⟨⟨S, hS⟩, f⟩).app _ x) := by
  refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩
    (FurtherTheory.isZeroVertex_iff_isZero (E.isStable ⟨S, hS⟩)).symm
  · exact IsZero.of_full_of_faithful_of_isZero (E.homotopyCategory ⟨S, hS⟩).functor
      ((chartPullback P f).obj (hoObj x)) h
  · obtain ⟨_, _⟩ := E.isTriangulated ⟨S, hS⟩
    exact (E.homotopyCategory ⟨S, hS⟩).functor.map_isZero h

/-- **A sheaf on a stack is zero if its pullbacks to all affine charts are.** -/
theorem isZero_of_forall_isZero_upperShriek {F : P.SheavesOnStack 𝒳}
    (h : ∀ (S : Over (Spec (.of k))) [IsAffine S.left] (f : S ⟶ ArtinStack.atlas 𝒳),
      IsZero ((upperShriek f).obj F)) : IsZero F := by
  obtain ⟨x, rfl⟩ : ∃ x : (stackSheaves P 𝒳) _⦋0⦌, hoObj x = F := ⟨F.as.as, rfl⟩
  refine (FurtherTheory.isZeroVertex_iff_isZero (isStableCategory_stackSheaves P 𝒳)).1
    (isZeroVertex_familyLimit _ ?_)
  rintro ⟨⟨S, hS⟩, f⟩
  exact (isZero_upperShriek_iff f).1 (h S f)

/-- **A sheaf on a stack is zero if it is zero on a smooth covering by affine charts.** -/
theorem isZero_of_smooth_cover {F : P.SheavesOnStack 𝒳}
    (h : ∀ u : 𝒳.obj, ∃ (r : 𝒳.arr) (S : Over (Spec (.of k))) (_ : IsAffine S.left)
      (f : S ⟶ ArtinStack.atlas 𝒳), Smooth f.left ∧ 𝒳.src r = u ∧
        𝒳.tgt r ∈ Set.range f.left ∧ IsZero ((upperShriek f).obj F)) : IsZero F := by
  refine isZero_of_forall_isZero_upperShriek fun T hT g => ?_
  obtain ⟨x, rfl⟩ : ∃ x : (stackSheaves P 𝒳) _⦋0⦌, hoObj x = F := ⟨F.as.as, rfl⟩
  let T' : AffineChart 𝒳 := ⟨⟨T, hT⟩, g⟩
  have h₁ : IsZeroVertex (familyLimit E.proj (Over.forget T'.scheme))
      ((familyLimit.restrict E.proj (AffineChart.toAffine 𝒳) T'.over).app _ x) := by
    refine isZeroVertex_of_smooth_cover fun t => ?_
    obtain ⟨r, S, hS, f, hf, hr, hs, h0⟩ := h (g.left t)
    obtain ⟨V, a, ha, hta, ⟨b⟩⟩ := T'.exists_smooth_neighbourhood ⟨⟨S, hS⟩, f⟩ hf t r hr hs
    have h₀ := isZeroVertex_eval_of_hom (AffineChart.toAffine 𝒳) b ((isZero_upperShriek_iff f).1 h0)
    rw [← familyLimit.restrict_eval] at h₀
    exact ⟨V, a, ha, hta, h₀⟩
  have h₂ := isZeroVertex_eval _ h₁ (Over.mk (𝟙 _))
  have e : T' = T'.over.obj (Over.mk (𝟙 _)) := congrArg (AffineChart.mk _) (Category.id_comp g).symm
  refine (isZero_upperShriek_iff g).2 (isZeroVertex_eval_of_hom _ (eqToHom e) ?_)
  rw [← familyLimit.restrict_eval]
  exact h₂

/-- A sheaf on a stack is zero if its pullbacks to all smooth affine charts are. -/
theorem isZero_of_forall_smooth {F : P.SheavesOnStack 𝒳}
    (h : ∀ (S : Over (Spec (.of k))) [IsAffine S.left] (f : S ⟶ ArtinStack.atlas 𝒳),
      Smooth f.left → IsZero ((upperShriek f).obj F)) : IsZero F := by
  refine isZero_of_smooth_cover fun u => ?_
  obtain ⟨U, hU, hu, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := u) trivial
  have h₁ : 𝒳.src (𝒳.unit u) = u := by rw [← Scheme.Hom.comp_apply, 𝒳.unit_src]; rfl
  have h₂ : 𝒳.tgt (𝒳.unit u) = u := by rw [← Scheme.Hom.comp_apply, 𝒳.unit_tgt]; rfl
  have hf : Smooth U.ι := inferInstance
  let f : Over.mk (U.ι ≫ 𝒳.toBase) ⟶ ArtinStack.atlas 𝒳 := Over.homMk U.ι
  have : IsAffine (Over.mk (U.ι ≫ 𝒳.toBase)).left := hU
  exact ⟨𝒳.unit u, Over.mk (U.ι ≫ 𝒳.toBase), this, f, hf, h₁, ⟨⟨u, hu⟩, h₂.symm⟩, h _ f hf⟩

end ComplementaryLemmas

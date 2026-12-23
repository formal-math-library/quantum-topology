import Canon.AlgebraicGeometry.AlgebraicSpace.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Sites.SubcanonicalOver
import Mathlib.RingTheory.Etale.Pi

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry

section Relation

variable {S : Scheme.{u}}

/-- The trivial relation `R = U` (the diagonal, `s = t = 𝟙`) on any `S`-scheme `U` is an étale
equivalence relation: `R(T)` is equality on `U(T)`. No étaleness of `U` over `S` is needed.
Catalogue: nt-def-tale-equivalence-relation. -/
theorem IsEtaleEquivalenceRelation.id (U : Over S) : IsEtaleEquivalenceRelation (𝟙 U) (𝟙 U) where
  right_cancellation _ x y hs _ := by rwa [Category.comp_id, Category.comp_id] at hs
  equivalence _ :=
    ⟨fun a => ⟨a, Category.comp_id a, Category.comp_id a⟩, fun ⟨r, h₁, h₂⟩ => ⟨r, h₂, h₁⟩,
      fun ⟨r, h₁, h₂⟩ ⟨_, h₃, h₄⟩ => ⟨r, h₁, h₂.trans (h₃.symm.trans h₄)⟩⟩
  etale_fst := by rw [Over.id_left]; infer_instance
  etale_snd := by rw [Over.id_left]; infer_instance
  surjective_fst := by rw [Over.id_left]; infer_instance
  surjective_snd := by rw [Over.id_left]; infer_instance

/-- Agreement with Mathlib's internal equivalence relations: for a jointly monic pair
`p₁ p₂ : R ⟶ X` in a category where `p₂` and `p₁` have a pullback, Milne's pointwise condition
(a), that for every object `T` the relation on `T ⟶ X` given by `a ~ b` iff some `r : T ⟶ R`
has `r ≫ p₁ = a` and `r ≫ p₂ = b` is an equivalence relation, is equivalent to
`IsEquivalenceRelation p₁ p₂`.
Catalogue: nt-def-tale-equivalence-relation. -/
theorem isEquivalenceRelation_iff_forall_equivalence {C : Type*} [Category* C] {R X : C}
    (p₁ p₂ : R ⟶ X) [JointlyMono₂ p₁ p₂] [Limits.HasPullback p₂ p₁] :
    IsEquivalenceRelation p₁ p₂ ↔
      ∀ T : C, Equivalence fun a b : T ⟶ X => ∃ r : T ⟶ R, r ≫ p₁ = a ∧ r ≫ p₂ = b := by
  open Limits in
  constructor
  · rintro ⟨⟨e⟩⟩ T
    refine ⟨fun a => ⟨a ≫ e.r, by simp, by simp⟩, fun ⟨r, h₁, h₂⟩ => ⟨r ≫ e.s, ?_, ?_⟩,
      fun ⟨r, h₁, h₂⟩ ⟨r', h₃, h₄⟩ => ?_⟩
    · rw [Category.assoc, e.symmetry₁, h₂]
    · rw [Category.assoc, e.symmetry₂, h₁]
    · let l := PullbackCone.IsLimit.lift e.isLimit r r' (h₂.trans h₃.symm)
      refine ⟨l ≫ e.t, ?_, ?_⟩
      · rw [Category.assoc, e.transitivity₁, PullbackCone.IsLimit.lift_fst_assoc, h₁]
      · rw [Category.assoc, e.transitivity₂, PullbackCone.IsLimit.lift_snd_assoc, h₄]
  · intro h
    obtain ⟨r, hr₁, hr₂⟩ := (h X).refl (𝟙 X)
    obtain ⟨s, hs₁, hs₂⟩ := (h R).symm ⟨𝟙 R, rfl, rfl⟩
    obtain ⟨t, ht₁, ht₂⟩ := (h (pullback p₂ p₁)).trans ⟨pullback.fst p₂ p₁, rfl, rfl⟩
      ⟨pullback.snd p₂ p₁, pullback.condition.symm, rfl⟩
    rw [Category.id_comp] at hs₁ hs₂
    exact EquivalenceRelation.isEquivalenceRelation
      { toJointlyMono₂ := inferInstance
        r := r
        reflexivity₁ := hr₁
        reflexivity₂ := hr₂
        s := s
        symmetry₁ := hs₁
        symmetry₂ := hs₂
        c := pullback.cone p₂ p₁
        isLimit := pullback.isLimit p₂ p₁
        t := t
        transitivity₁ := ht₁
        transitivity₂ := ht₂ }

/-- An étale equivalence relation `s t : R ⟶ U` is an internal equivalence relation in `Over S`
in Mathlib's sense: condition (a) agrees with `IsEquivalenceRelation s t`.
Catalogue: nt-def-tale-equivalence-relation. -/
theorem IsEtaleEquivalenceRelation.isEquivalenceRelation {U R : Over S} {s t : R ⟶ U}
    (h : IsEtaleEquivalenceRelation s t) : IsEquivalenceRelation s t :=
  have := h.toJointlyMono₂
  (isEquivalenceRelation_iff_forall_equivalence s t).2 h.equivalence

end Relation

/-- `Spec(ℤ × ℤ)`, two points over `Spec ℤ` via the diagonal `ℤ → ℤ × ℤ`. -/
noncomputable def twoPoints : Over (Spec (.of ℤ)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℤ (ℤ × ℤ))))

/-- The involution of `Spec(ℤ × ℤ)` over `Spec ℤ` induced by swapping the factors. -/
noncomputable def swapTwoPoints : twoPoints ⟶ twoPoints :=
  Over.homMk (Spec.map (CommRingCat.ofHom (RingEquiv.prodComm (R := ℤ) (S := ℤ)).toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext_int _ _)))

/-- The graph `R = U → U × U`, `u ↦ (u, σ u)`, of the swap involution `σ` of `Spec(ℤ × ℤ)` over
`Spec ℤ` is not an étale equivalence relation: both projections are isomorphisms (so étale and
surjective) and `(𝟙, σ)` is monic, but the relation is not reflexive, since `σ ≠ 𝟙`.
Catalogue: nt-def-tale-equivalence-relation. -/
theorem not_isEtaleEquivalenceRelation_swap :
    ¬ IsEtaleEquivalenceRelation (𝟙 twoPoints) swapTwoPoints := by
  intro h
  obtain ⟨r, h₁, h₂⟩ := (h.equivalence twoPoints).refl (𝟙 twoPoints)
  rw [Category.comp_id] at h₁
  subst h₁
  rw [Category.id_comp] at h₂
  have h₃ := congrArg (fun f => f.left) h₂
  have h₄ : Spec.map (CommRingCat.ofHom (RingEquiv.prodComm (R := ℤ) (S := ℤ)).toRingHom) =
      Spec.map (𝟙 (CommRingCat.of (ℤ × ℤ))) := by
    rw [Spec.map_id]; exact h₃
  rw [Spec.map_inj] at h₄
  have h₅ : ((1, 0) : ℤ × ℤ).swap = (1, 0) := congrArg (fun f => f.hom ((1, 0) : ℤ × ℤ)) h₄
  simp at h₅

/-- The big étale topology is subcanonical (it is coarser than the pro-étale topology). A helper:
it makes the functor of points of a scheme a sheaf. -/
instance : Scheme.etaleTopology.{u}.Subcanonical :=
  .of_le Scheme.etaleTopology_le_proetaleTopology

section Space

variable {S : Scheme.{u}}

/-- Every `S`-scheme `X` is an algebraic space: its functor of points, a sheaf on the big étale
site of `S`, is presented by the chart `U = X` with the trivial relation and `π = 𝟙`.
Catalogue: nt-def-algebraic-space-2. -/
theorem isAlgebraicSpaceSheaf_yoneda (X : Over S) :
    IsAlgebraicSpaceSheaf S ((Scheme.etaleTopology.over S).yoneda.obj X) :=
  ⟨{ U := X
     R := X
     s := 𝟙 X
     t := 𝟙 X
     isEtaleEquivalenceRelation := IsEtaleEquivalenceRelation.id X
     π := 𝟙 _
     app_eq_app_iff := fun _ a b => by
       change a = b ↔ _
       simp
     isLocallySurjective := inferInstance }⟩

/-- In any presentation `R ⇉ U → F` of an algebraic space, the two composites `R → U → F`
agree: related points have the same image.
Catalogue: nt-def-algebraic-space-2. -/
theorem AlgebraicSpace.Presentation.yoneda_map_s_comp_π
    {F : Sheaf (Scheme.etaleTopology.over S) (Type u)} (P : AlgebraicSpace.Presentation F) :
    yoneda.map P.s ≫ P.π = yoneda.map P.t ≫ P.π := by
  ext T a
  exact (P.app_eq_app_iff (T := T.unop) (a ≫ P.s) (a ≫ P.t)).2 ⟨a, rfl, rfl⟩

/-- If a sheaf `F` has a section over an `S`-scheme `T` with a point, the chart `U` of any
presentation of `F` is nonempty: the section lifts to `U` étale-locally on `T`.
Catalogue: nt-def-algebraic-space-2. -/
theorem AlgebraicSpace.Presentation.nonempty_U
    {F : Sheaf (Scheme.etaleTopology.over S) (Type u)} (P : AlgebraicSpace.Presentation F)
    {T : Over S} (x : F.obj.obj (op T)) (p : T.left) : Nonempty P.U.left := by
  have hx : Sieve.overEquiv T (Presheaf.imageSieve P.π x) ∈ Scheme.etaleTopology T.left :=
    P.isLocallySurjective.imageSieve_mem x
  obtain ⟨𝒰, hle⟩ := (Scheme.mem_grothendieckTopology_iff (P := @Etale)).1 hx
  have := Scheme.instJointlySurjectivePrecoverage (P := @Etale)
  obtain ⟨i, y, -⟩ := 𝒰.exists_eq p
  have hi := (Sieve.overEquiv_iff _ _).1 (hle _ _ (Presieve.ofArrows.mk i))
  obtain ⟨a, -⟩ := hi
  exact ⟨(show Over.mk (𝒰.f i ≫ T.hom) ⟶ P.U from a).left y⟩

end Space

namespace EtaleKernelPair

open Limits

section KernelPair

variable {S : Scheme.{u}} {U X : Over S} (p : U ⟶ X)

/-- The kernel pair `U ×_X U` of `p : U ⟶ X`, an `S`-scheme via `U`. -/
noncomputable abbrev obj : Over S :=
  Over.mk (pullback.fst p.left p.left ≫ U.hom)

/-- The first projection `U ×_X U ⟶ U`. -/
noncomputable def fst : obj p ⟶ U :=
  Over.homMk (pullback.fst p.left p.left)

/-- The second projection `U ×_X U ⟶ U`. -/
noncomputable def snd : obj p ⟶ U :=
  Over.homMk (pullback.snd p.left p.left) (by
    change pullback.snd p.left p.left ≫ U.hom = pullback.fst p.left p.left ≫ U.hom
    rw [← Over.w p, ← Category.assoc, ← Category.assoc, pullback.condition])

/-- The first projection on underlying schemes. -/
@[simp]
theorem fst_left : (fst p).left = pullback.fst p.left p.left := rfl

/-- The second projection on underlying schemes. -/
@[simp]
theorem snd_left : (snd p).left = pullback.snd p.left p.left := rfl

/-- Two `T`-points of `U` are related by the kernel pair iff they have the same image in `X`. -/
theorem rel_iff {T : Over S} (a b : T ⟶ U) :
    (∃ r : T ⟶ obj p, r ≫ fst p = a ∧ r ≫ snd p = b) ↔
      a ≫ p = b ≫ p := by
  constructor
  · rintro ⟨r, rfl, rfl⟩
    ext
    simp only [Over.comp_left, Category.assoc, fst_left, snd_left]
    rw [pullback.condition]
  · intro h
    have h' : a.left ≫ p.left = b.left ≫ p.left := congrArg CommaMorphism.left h
    refine ⟨Over.homMk (pullback.lift a.left b.left h') (by
      change pullback.lift a.left b.left h' ≫ pullback.fst p.left p.left ≫ U.hom = T.hom
      rw [pullback.lift_fst_assoc, Over.w a]), ?_, ?_⟩
    · ext; exact pullback.lift_fst _ _ _
    · ext; exact pullback.lift_snd _ _ _

variable [Etale p.left] [Surjective p.left]

/-- The kernel pair of an étale surjective `S`-morphism is an étale equivalence relation. -/
theorem isEtaleEquivalenceRelation :
    IsEtaleEquivalenceRelation (fst p) (snd p) where
  right_cancellation T x y hs ht := by
    ext
    apply pullback.hom_ext
    · exact congrArg CommaMorphism.left hs
    · exact congrArg CommaMorphism.left ht
  equivalence T := by
    simp only [rel_iff]
    exact ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩
  etale_fst := by rw [fst_left]; infer_instance
  etale_snd := by rw [snd_left]; infer_instance
  surjective_fst := by rw [fst_left]; infer_instance
  surjective_snd := by rw [snd_left]; infer_instance

/-- The sieve on `X` generated by an étale surjective `p : U ⟶ X` covers `X` in the big étale
topology of `S`. -/
theorem generate_singleton_mem :
    Sieve.generate (Presieve.singleton p) ∈ (Scheme.etaleTopology.over S) X := by
  rw [GrothendieckTopology.mem_over_iff]
  refine Scheme.etaleTopology.superset_covering ?_
    (Precoverage.generate_mem_toGrothendieck
      ((Scheme.singleton_mem_precoverage_iff _ p.left).2 ⟨p.left.surjective, inferInstance⟩))
  rintro Z g ⟨W, h, _, ⟨⟩, rfl⟩
  rw [Sieve.overEquiv_iff]
  refine ⟨U, Over.homMk h (by simp [Over.w p]), p, Presieve.singleton.mk, ?_⟩
  ext
  rfl

/-- The kernel pair `U ×_X U ⇉ U` of an étale surjective `p : U ⟶ X` with the quotient map
`p : U → X` presents the functor of points of `X` as an algebraic space. -/
noncomputable def presentation :
    AlgebraicSpace.Presentation ((Scheme.etaleTopology.over S).yoneda.obj X) where
  U := U
  R := obj p
  s := fst p
  t := snd p
  isEtaleEquivalenceRelation := isEtaleEquivalenceRelation p
  π := yoneda.map p
  app_eq_app_iff _ a b := (rel_iff p a b).symm
  isLocallySurjective := ⟨fun {T} x => by
    refine GrothendieckTopology.superset_covering _ ?_
      (GrothendieckTopology.pullback_stable _ (x : T ⟶ X)
        (generate_singleton_mem p))
    rintro V g ⟨W, h, _, ⟨⟩, hg⟩
    exact ⟨h, hg⟩⟩

end KernelPair

section TwoLines

/-- The affine line `𝔸¹_ℤ = Spec ℤ[X]` over `Spec ℤ`. -/
noncomputable def affineLine : Over (Spec (.of ℤ)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℤ (Polynomial ℤ))))

/-- The map `Spec(ℤ[X]²) ⟶ Spec ℤ[X]` of the diagonal `ℤ[X] → ℤ[X]²`, collapsing two disjoint
copies of the affine line onto one. -/
noncomputable def collapse : Spec (.of (Fin 2 → Polynomial ℤ)) ⟶ Spec (.of (Polynomial ℤ)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (Polynomial ℤ) (Fin 2 → Polynomial ℤ)))

/-- Two disjoint copies of the affine line, `Spec(ℤ[X]²) = 𝔸¹ ⊔ 𝔸¹`, over `Spec ℤ`. -/
noncomputable def twoLines : Over (Spec (.of ℤ)) :=
  Over.mk (collapse ≫ affineLine.hom)

/-- The étale cover `𝔸¹ ⊔ 𝔸¹ ⟶ 𝔸¹`, the identity on each copy, as a map over `Spec ℤ`. -/
noncomputable def twoLinesToLine : twoLines ⟶ affineLine :=
  Over.homMk collapse

instance : Etale twoLinesToLine.left :=
  HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr inferInstance)

instance : Surjective twoLinesToLine.left := by
  let e : Spec (.of (Polynomial ℤ)) ⟶ Spec (.of (Fin 2 → Polynomial ℤ)) :=
    Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : Fin 2 => Polynomial ℤ) 0))
  have he : e ≫ twoLinesToLine.left = 𝟙 _ := by
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp, ← Spec.map_id]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => rfl))
  have : Surjective (e ≫ twoLinesToLine.left) := by rw [he]; exact ⟨fun x => ⟨x, rfl⟩⟩
  exact Surjective.of_comp e _

end TwoLines

end EtaleKernelPair

/-- The étale equivalence relation on `𝔸¹ ⊔ 𝔸¹ = Spec(ℤ[X]²)` over `Spec ℤ` identifying the two
copies of the affine line: the kernel pair `Spec(ℤ[X]²) ×_{𝔸¹} Spec(ℤ[X]²) = Spec(ℤ[X]⁴)`,
four copies of `𝔸¹` (the diagonal and the graph of the swap), of the étale cover
`𝔸¹ ⊔ 𝔸¹ → 𝔸¹`. Both projections are étale, surjective and not isomorphisms.
Catalogue: nt-def-tale-equivalence-relation. -/
theorem etaleRelAffineLine :
    IsEtaleEquivalenceRelation (EtaleKernelPair.fst EtaleKernelPair.twoLinesToLine)
      (EtaleKernelPair.snd EtaleKernelPair.twoLinesToLine) :=
  EtaleKernelPair.isEtaleEquivalenceRelation EtaleKernelPair.twoLinesToLine

/-- The affine line `𝔸¹_ℤ`, as a sheaf on the big étale site of `Spec ℤ`, presented as the
quotient of the étale chart `𝔸¹ ⊔ 𝔸¹` by the relation identifying the two copies.
Catalogue: nt-def-algebraic-space-2. -/
noncomputable def AlgebraicSpace.presentationAffineLine :
    AlgebraicSpace.Presentation
      ((Scheme.etaleTopology.over (Spec (.of ℤ))).yoneda.obj EtaleKernelPair.affineLine) :=
  EtaleKernelPair.presentation EtaleKernelPair.twoLinesToLine

end AlgebraicGeometry

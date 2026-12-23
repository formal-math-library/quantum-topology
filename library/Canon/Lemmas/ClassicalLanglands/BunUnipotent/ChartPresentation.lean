import Canon.Lemmas.ClassicalLanglands.BunUnipotent.LiftSection
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.RadicalPoints

/-!
# Bundles with fixed torus bundle as double cosets on two charts

With sections of the torus bundle on two charts of `C` differing by `t`, the bundles on `C × S` for
affine `S = Spec A` with the fixed torus bundle are given by the points of the radical on the
overlap, and their maps by pairs of points on the charts: `Bun_{N,F}` is presented by the cospan
`N(R₀ ⊗ A) → N(R ⊗ A) ← N(R₁ ⊗ A)` twisted by `t`.

## Main results

* `HopfAlgebra.BorelTorus.exists_radical_lift`: sections of the torus bundle lift over affine
  schemes.
* `HopfAlgebra.BorelTorus.exists_presentation`: the presentation.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open BeilinsonDrinfeldGrassmannian ClassicalLanglands
open scoped MonObj TensorProduct
open PositiveGradedBialgebra BunUnipotent BunUnipotent.Cospan

namespace HopfAlgebra.BorelTorus

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  [CharZero k] [Algebra.FiniteType k H] [DecidableEq X] {deg : X →+ ℤ}
  (hA : IsPositiveGrading deg (CharacterAction.conjugation P.isNormalised_radical).grading)
  {C : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.torusGroup C}

omit [CharZero k] [Algebra.FiniteType k H] [DecidableEq X] in
/-- The Borel subgroup is flat over the field. -/
theorem flat_borelGroup_hom : Flat P.borelGroup.hom := inferInstance

omit [CharZero k] [DecidableEq X] in
/-- The Borel subgroup is locally of finite presentation over the field. -/
theorem locallyOfFinitePresentation_borelGroup_hom :
    LocallyOfFinitePresentation P.borelGroup.hom := by
  have : Algebra.FiniteType k (H ⧸ P.borel) :=
    .of_surjective (Ideal.Quotient.mkₐ k P.borel) (Ideal.Quotient.mkₐ_surjective k P.borel)
  have : Algebra.FinitePresentation k (H ⧸ P.borel) :=
    Algebra.FinitePresentation.of_finiteType.mp this
  exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
    (RingHom.finitePresentation_algebraMap.mpr this)

variable {r : AddMonoidAlgebra k X →ₐc[k] H ⧸ P.borel} (hinj : Function.Injective P.productHom)
  (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)

include hA hinj hr in
/-- Over an affine scheme a section of the torus bundle lifts to a bundle inducing it. -/
theorem exists_radical_lift {Y : Over (Spec (CommRingCat.of k))} {q : Y ⟶ C}
    {E : SchemeTorsor P.borelGroup Y} {h : E.tot ⟶ F.tot} (hh : InducesTorusTorsor q E F h)
    {A : CommAlgCat.{u} k} (u : affineBase A ⟶ Y) (s : affineBase A ⟶ F.tot)
    (hs : s ≫ F.proj = u ≫ q) : ∃ e : affineBase A ⟶ E.tot, e ≫ E.proj = u ∧ e ≫ h = s := by
  let _ : RightActObj P.borelGroup E.tot :=
    { act := E.act, act_one := E.action.act_one_point, act_mul := E.action.act_mul }
  let _ : RightActObj P.torusGroup F.tot :=
    { act := F.act, act_one := F.action.act_one_point, act_mul := F.action.act_mul }
  have := E.flat
  have := E.surjective
  have := E.locallyOfFinitePresentation
  have : Algebra.FiniteType k (H ⧸ P.radical) :=
    .of_surjective (Ideal.Quotient.mkₐ k P.radical) (Ideal.Quotient.mkₐ_surjective k P.radical)
  obtain ⟨I, ⟨G⟩⟩ := exists_generators (k := k)
    (𝒜 := (CharacterAction.conjugation P.isNormalised_radical).grading)
  have : Finite I := G.finite hA
  exact exists_lift_section (i := P.torusInclusion) (j := P.radicalInclusion)
    E.isPullback F.isPullback hh.comp_proj
    (fun x τ => by
      change lift x (τ ≫ P.torusInclusion) ≫ E.act ≫ h = lift (x ≫ h) τ ≫ F.act
      have := lift x τ ≫= hh.torus_equivariant
      simpa [comp_lift_assoc] using this)
    (fun x n => by
      change lift x (n ≫ P.radicalInclusion) ≫ E.act ≫ h = x ≫ h
      have := lift x n ≫= hh.radical_invariant
      simpa [comp_lift_assoc] using this)
    (fun A _ _ b => exists_torus_mul_radical hinj hr b)
    (fun A _ _ n n' => radicalInclusion_cancel)
    (fun B _ _ _ _ _ g hg => G.exists_specPoint_eq_inv_mul_of_cocycle hA g hg) u s hs

variable {R₀ R₁ R : CommAlgCat.{u} k} {a₀ : R₀ ⟶ R} {a₁ : R₁ ⟶ R}

omit [CharZero k] [Algebra.FiniteType k H] [DecidableEq X] in
/-- An arrow over a map of algebras intertwines the transitions of the frames. -/
theorem carries_frame_iff (c : TwoCharts X C F R₀ R₁ R a₀ a₁) {A B : CommAlgCat.{u} k} (f : A ⟶ B)
    {g : Points k (H ⧸ P.radical) ((chartFunctor R).obj A)}
    {g' : Points k (H ⧸ P.radical) ((chartFunctor R).obj B)}
    (l : Points k (H ⧸ P.radical) ((chartFunctor R₀).obj B))
    (m : Points k (H ⧸ P.radical) ((chartFunctor R₁).obj B)) :
    (P.radicalCospan a₀ a₁ c.point).Carries g'
        ((P.radicalCospan a₀ a₁ c.point).M.map f g) (l, m) ↔
      ((c.frame B).res₀ ≫ radicalPoint _ l ≫ P.radicalInclusion) *
          ((radicalPoint _ g' ≫ P.radicalInclusion) * ((c.frame B).point ≫ P.torusInclusion)) =
        ((c.frameMap f).mapOverlap ≫ radicalPoint _ g ≫ P.radicalInclusion) *
            ((c.frame B).point ≫ P.torusInclusion) *
          ((c.frame B).res₁ ≫ radicalPoint _ m ≫ P.radicalInclusion) := by
  refine (carries_iff a₀ a₁ c.point g' (pointsMap k (H ⧸ P.radical)
    ((chartFunctor R).map f).hom g) l m).trans ?_
  rw [← affineMap_radicalPoint, Category.assoc]
  rfl

omit [CharZero k] [Algebra.FiniteType k H] [DecidableEq X] in
/-- Translations of sections by points of the radical compose as arrows. -/
theorem radical_lift_comp (R : CommAlgCat.{u} k) {A B D : CommAlgCat.{u} k} (f : A ⟶ B) (f' : B ⟶ D)
    {Y Y' : Over (Spec (CommRingCat.of k))} {φ : Y' ⟶ Y}
    {E : SchemeTorsor P.borelGroup Y} {E' : SchemeTorsor P.borelGroup Y'}
    {S : Over (Spec (CommRingCat.of k))}
    {e : affineBase ((chartFunctor R).obj A) ⟶ E.tot}
    {e' : affineBase ((chartFunctor R).obj B) ⟶ E'.tot}
    {e'' : affineBase ((chartFunctor R).obj D) ⟶ S} {u : E'.tot ⟶ E.tot} {u' : S ⟶ E'.tot}
    {n : Points k (H ⧸ P.radical) ((chartFunctor R).obj B)}
    {n' : Points k (H ⧸ P.radical) ((chartFunctor R).obj D)} (hu : IsBaseChange E' E φ u)
    (he : e' ≫ u = lift (affineMap ((chartFunctor R).map f) ≫ e)
      (radicalPoint _ n ≫ P.radicalInclusion) ≫ E.act)
    (he' : e'' ≫ u' = lift (affineMap ((chartFunctor R).map f') ≫ e')
      (radicalPoint _ n' ≫ P.radicalInclusion) ≫ E'.act) :
    e'' ≫ u' ≫ u = lift (affineMap ((chartFunctor R).map (f ≫ f')) ≫ e)
      (radicalPoint _ (pointsMap k (H ⧸ P.radical) ((chartFunctor R).map f').hom n * n') ≫
        P.radicalInclusion) ≫ E.act := by
  rw [reassoc_of% he', hu.act, comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc, he,
    comp_lift_assoc, ← E.action.act_mul, ← Category.assoc (affineMap _) (affineMap _),
    ← affineMap_comp, ← Functor.map_comp, ← Category.assoc (affineMap _) (radicalPoint _ n),
    affineMap_radicalPoint, ← MonObj.mul_comp, ← map_mul]

include hA hinj hr in
/-- A bundle with the fixed torus bundle on `C × Spec A` is given by a point of the radical. -/
theorem exists_transition_point (c : TwoCharts X C F R₀ R₁ R a₀ a₁) {A : CommAlgCat.{u} k}
    {T : SchemeTorsor P.borelGroup (C ⊗ affineBase A)} {v : T.tot ⟶ F.tot}
    (hv : InducesTorusTorsor (fst C (affineBase A)) T F v) :
    ∃ (g : Points k (H ⧸ P.radical) ((chartFunctor R).obj A))
      (x₀ : (c.frame A).piece₀ ⟶ T.tot) (x₁ : (c.frame A).piece₁ ⟶ T.tot),
      (c.frame A).IsTransition (borelProjection r) P.torusInclusion P.radicalInclusion T v x₀ x₁
        (radicalPoint _ g) := by
  obtain ⟨x₀, hx₀, hx₀'⟩ := exists_radical_lift hA hinj hr hv (c.frame A).incl₀
    (c.frame A).sect₀ (c.frame A).sect₀_proj
  obtain ⟨x₁, hx₁, hx₁'⟩ := exists_radical_lift hA hinj hr hv (c.frame A).incl₁
    (c.frame A).sect₁ (c.frame A).sect₁_proj
  obtain ⟨hv₁, hv₂⟩ := (inducesTorusTorsor_iff hinj hr).mp hv
  obtain ⟨n, hn, -⟩ := SchemeTorsor.TwoPieceFrame.existsUnique_isTransition
    (torusInclusion_borelProjection hr) (c.frame A)
    (fun b hb => existsUnique_radical_point hinj hr b hb) hv₂ hv₁ hx₀ hx₁ hx₀' hx₁'
  obtain ⟨g, rfl⟩ := (radicalPoint ((chartFunctor R).obj A)).surjective n
  exact ⟨g, x₀, x₁, hn⟩

include hr in
omit [CharZero k] [DecidableEq X] in
/-- Bundles with equal points are isomorphic. -/
theorem exists_map_of_isTransition (c : TwoCharts X C F R₀ R₁ R a₀ a₁) {A : CommAlgCat.{u} k}
    {E E' : SchemeTorsor P.borelGroup (C ⊗ affineBase A)} {h : E.tot ⟶ F.tot}
    {h' : E'.tot ⟶ F.tot} {e₀ : (c.frame A).piece₀ ⟶ E.tot} {e₁ : (c.frame A).piece₁ ⟶ E.tot}
    {e₀' : (c.frame A).piece₀ ⟶ E'.tot} {e₁' : (c.frame A).piece₁ ⟶ E'.tot}
    {n : (c.frame A).overlap ⟶ P.radicalGroup}
    (hE : (c.frame A).IsTransition (borelProjection r) P.torusInclusion P.radicalInclusion
      E h e₀ e₁ n)
    (hE' : (c.frame A).IsTransition (borelProjection r) P.torusInclusion P.radicalInclusion
      E' h' e₀' e₁' n) :
    ∃ w : E'.tot ⟶ E.tot,
      IsBaseChange E' E (C ◁ 𝟙 (affineBase A)) w ∧ w ≫ h = h' := by
  have := flat_borelGroup_hom (P := P)
  have := locallyOfFinitePresentation_borelGroup_hom (P := P)
  let m : (c.frame A).Map (c.frame A) (C ◁ 𝟙 (affineBase A)) :=
    { map₀ := 𝟙 _, map₁ := 𝟙 _, mapOverlap := 𝟙 _
      map₀_incl := by simp, map₁_incl := by simp
      res₀_map := by simp, res₁_map := by simp
      map₀_sect := by simp, map₁_sect := by simp, map_point := by simp }
  obtain ⟨w, ⟨hw, hw', -⟩, -⟩ := hE.existsUnique_map m (radicalInclusion_borelProjection hr) hE' 1 1
    (by simp [m])
  exact ⟨w, hw, hw'⟩

include hA hinj hr in
/-- **Bundles with the fixed torus bundle on `C × Spec A` are the double cosets of the radical on
two charts.** The object of a point is the bundle with this transition. -/
theorem exists_presentation (c : TwoCharts X C F R₀ R₁ R a₀ a₁) :
    ∃ π : Presentation (BunFixedTorus.toBase (P := P) (C := C) (F := F))
        (P.radicalCospan a₀ a₁ c.point),
      ∀ {A : CommAlgCat.{u} k} {T : SchemeTorsor P.borelGroup (C ⊗ affineBase A)}
        {v : T.tot ⟶ F.tot} (hv : InducesTorusTorsor (fst C (affineBase A)) T F v)
        {x₀ : (c.frame A).piece₀ ⟶ T.tot} {x₁ : (c.frame A).piece₁ ⟶ T.tot}
        {g : Points k (H ⧸ P.radical) ((chartFunctor R).obj A)},
        (c.frame A).IsTransition (borelProjection r) P.torusInclusion P.radicalInclusion T v x₀ x₁
          (radicalPoint _ g) →
        ∃ φ : (⟨⟨affineBase A, T⟩, v, hv⟩ : BunFixedTorus P C F) ⟶ π.obj A g,
          BunFixedTorus.toBase.map φ = eqToHom (π.obj_base A g).symm := by
  have := flat_borelGroup_hom (P := P)
  have := locallyOfFinitePresentation_borelGroup_hom (P := P)
  have hi := torusInclusion_borelProjection (r := r) hr
  have hj := radicalInclusion_borelProjection (r := r) hr
  have hker : ∀ {D : Over (Spec (CommRingCat.of k))} (b : D ⟶ P.borelGroup),
      b ≫ borelProjection r = 1 → ∃! n : D ⟶ P.radicalGroup, n ≫ P.radicalInclusion = b :=
    fun b hb => existsUnique_radical_point hinj hr b hb
  choose E h e₀ e₁ hE using fun (A : CommAlgCat.{u} k)
      (g : Points k (H ⧸ P.radical) ((chartFunctor R).obj A)) =>
    SchemeTorsor.TwoPieceFrame.exists_isTransition hi hj (c.frame A) (radicalPoint _ g)
  let obj : ∀ A, Points k (H ⧸ P.radical) ((chartFunctor R).obj A) → BunFixedTorus P C F :=
    fun A g => ⟨⟨affineBase A, E A g⟩, h A g,
      (inducesTorusTorsor_iff hinj hr).mpr ⟨(hE A g).proj, (hE A g).equivariant⟩⟩
  have hmap : ∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B)
      {g : Points k (H ⧸ P.radical) ((chartFunctor R).obj A)}
      {g' : Points k (H ⧸ P.radical) ((chartFunctor R).obj B)}
      (q : (P.radicalCospan a₀ a₁ c.point).L.obj B × (P.radicalCospan a₀ a₁ c.point).R.obj B),
      (P.radicalCospan a₀ a₁ c.point).Carries g' ((P.radicalCospan a₀ a₁ c.point).M.map f g) q →
      ∃! u : (E B g').tot ⟶ (E A g).tot, IsBaseChange (E B g') (E A g) (C ◁ affineMap f) u ∧
        u ≫ h A g = h B g' ∧
        e₀ B g' ≫ u = lift ((c.frameMap f).map₀ ≫ e₀ A g)
          (radicalPoint _ q.1 ≫ P.radicalInclusion) ≫ (E A g).act ∧
        e₁ B g' ≫ u = lift ((c.frameMap f).map₁ ≫ e₁ A g)
          (radicalPoint _ q.2 ≫ P.radicalInclusion) ≫ (E A g).act := by
    intro A B f g g' q hq
    exact (hE A g).existsUnique_map (c.frameMap f) hj (hE B g') _ _
      ((carries_frame_iff c f q.1 q.2).mp hq)
  choose u hu huniq using @hmap
  let arrow : ∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B)
      {g : (P.radicalCospan a₀ a₁ c.point).M.obj A} {g' : (P.radicalCospan a₀ a₁ c.point).M.obj B}
      (q : (P.radicalCospan a₀ a₁ c.point).L.obj B × (P.radicalCospan a₀ a₁ c.point).R.obj B),
      (P.radicalCospan a₀ a₁ c.point).Carries g' ((P.radicalCospan a₀ a₁ c.point).M.map f g) q →
      (obj B g' ⟶ obj A g) := fun {A B} f {g g'} q hq =>
    ⟨⟨affineMap f, ⟨u f (g := g) (g' := g') q hq, (hu f q hq).1.isPullback,
      (hu f q hq).1.act⟩⟩, (hu f q hq).2.1⟩
  have arrow_eq : ∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B)
      {g : (P.radicalCospan a₀ a₁ c.point).M.obj A} {g' : (P.radicalCospan a₀ a₁ c.point).M.obj B}
      (q : (P.radicalCospan a₀ a₁ c.point).L.obj B × (P.radicalCospan a₀ a₁ c.point).R.obj B)
      (hq : (P.radicalCospan a₀ a₁ c.point).Carries g'
        ((P.radicalCospan a₀ a₁ c.point).M.map f g) q)
      (φ : obj B g' ⟶ obj A g), φ.bundle.base = affineMap f →
      e₀ B g' ≫ φ.bundle.map.hom = lift ((c.frameMap f).map₀ ≫ e₀ A g)
          (radicalPoint _ q.1 ≫ P.radicalInclusion) ≫ (E A g).act →
      e₁ B g' ≫ φ.bundle.map.hom = lift ((c.frameMap f).map₁ ≫ e₁ A g)
          (radicalPoint _ q.2 ≫ P.radicalInclusion) ≫ (E A g).act →
      φ = arrow f q hq := by
    intro A B f g g' q hq φ hb h₀ h₁
    refine BunFixedTorus.Hom.ext (Bun.Hom.ext' hb (huniq f q hq _ ⟨⟨?_, φ.bundle.map.act_hom⟩,
      φ.hom_toFixed, h₀, h₁⟩))
    exact (congrArg (fun x => IsPullback φ.bundle.map.hom (E B g').proj (E A g).proj (C ◁ x))
      hb).mp φ.bundle.map.isPullback
  have hobj : ∀ {A : CommAlgCat.{u} k} {T : SchemeTorsor P.borelGroup (C ⊗ affineBase A)}
      {v : T.tot ⟶ F.tot} (hv : InducesTorusTorsor (fst C (affineBase A)) T F v)
      {x₀ : (c.frame A).piece₀ ⟶ T.tot} {x₁ : (c.frame A).piece₁ ⟶ T.tot}
      {g : Points k (H ⧸ P.radical) ((chartFunctor R).obj A)},
      (c.frame A).IsTransition (borelProjection r) P.torusInclusion P.radicalInclusion T v x₀ x₁
        (radicalPoint _ g) →
      ∃ φ : (⟨⟨affineBase A, T⟩, v, hv⟩ : BunFixedTorus P C F) ⟶ obj A g,
        BunFixedTorus.toBase.map φ = eqToHom (rfl : affineBase A = affineBase A) := by
    intro A T v hv x₀ x₁ g hn
    obtain ⟨w, hw, hw'⟩ := exists_map_of_isTransition hr c (hE A g) hn
    exact ⟨⟨⟨𝟙 (affineBase A), ⟨w, hw.isPullback, hw.act⟩⟩, hw'⟩,
      (eqToHom_refl (affineBase A) rfl).symm⟩
  refine ⟨{
    obj := obj
    obj_base := fun _ _ => rfl
    arrow := arrow
    map_arrow := ?_
    arrow_comp := ?_
    arrow_injective := ?_
    exists_arrow := ?_
    exists_obj := ?_ }, fun hv _ _ _ hn => hobj hv hn⟩
  · intro A B f g g' q hq
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  · intro A B D f f' g g' g'' q q' hq hq' hq''
    exact arrow_eq (f ≫ f') _ hq'' _ (affineMap_comp f f').symm
      (radical_lift_comp R₀ f f' (hu f q hq).1 (hu f q hq).2.2.1 (hu f' q' hq').2.2.1)
      (radical_lift_comp R₁ f f' (hu f q hq).1 (hu f q hq).2.2.2 (hu f' q' hq').2.2.2)
  · intro A B f g g' q₁ q₂ h₁ h₂ he
    have he' : u f q₁ h₁ = u f q₂ h₂ :=
      congrArg (fun φ : obj B g' ⟶ obj A g => φ.bundle.map.hom) he
    obtain ⟨p, -, hp⟩ := (hE A g).existsUnique_arrow (c.frameMap f) hker hker (hE B g')
      (hu f q₂ h₂).1 (hu f q₂ h₂).2.1
    have e := (hp (radicalPoint _ q₁.1, radicalPoint _ q₁.2)
      ⟨he' ▸ (hu f q₁ h₁).2.2.1, he' ▸ (hu f q₁ h₁).2.2.2, (carries_frame_iff c f _ _).mp h₁⟩).trans
      (hp (radicalPoint _ q₂.1, radicalPoint _ q₂.2)
        ⟨(hu f q₂ h₂).2.2.1, (hu f q₂ h₂).2.2.2, (carries_frame_iff c f _ _).mp h₂⟩).symm
    exact Prod.ext ((radicalPoint _).injective (congrArg Prod.fst e))
      ((radicalPoint _).injective (congrArg Prod.snd e))
  · intro A B f g g' φ hφ
    have hb : φ.bundle.base = affineMap f :=
      hφ.trans ((Category.id_comp _).trans (Category.comp_id _))
    have hbc : IsBaseChange (E B g') (E A g) (C ◁ affineMap f) φ.bundle.map.hom := by
      exact ⟨(congrArg (fun x => IsPullback φ.bundle.map.hom (E B g').proj (E A g).proj (C ◁ x))
        hb).mp φ.bundle.map.isPullback, φ.bundle.map.act_hom⟩
    obtain ⟨⟨n₀, n₁⟩, ⟨h₀, h₁, hn⟩, -⟩ := (hE A g).existsUnique_arrow (c.frameMap f) hker hker
      (hE B g') hbc φ.hom_toFixed
    obtain ⟨l, rfl⟩ := (radicalPoint _).surjective n₀
    obtain ⟨m, rfl⟩ := (radicalPoint _).surjective n₁
    have hq := (carries_frame_iff c f (g := g) (g' := g') l m).mpr hn
    exact ⟨(l, m), hq, (arrow_eq f (g := g) (g' := g') (l, m) hq φ hb h₀ h₁).symm⟩
  · rintro A ⟨⟨S, T⟩, v, hv⟩ hx
    change S = affineBase A at hx
    subst hx
    obtain ⟨g, x₀, x₁, hn⟩ := exists_transition_point hA hinj hr c hv
    exact ⟨g, hobj hv hn⟩

include hA hinj hr in
/-- Bundles with the fixed torus bundle on `C × Spec A` have a presentation. -/
theorem nonempty_presentation (c : TwoCharts X C F R₀ R₁ R a₀ a₁) :
    Nonempty (Presentation (BunFixedTorus.toBase (P := P) (C := C) (F := F))
      (P.radicalCospan a₀ a₁ c.point)) :=
  have ⟨π, _⟩ := exists_presentation hA hinj hr c
  ⟨π⟩

end HopfAlgebra.BorelTorus

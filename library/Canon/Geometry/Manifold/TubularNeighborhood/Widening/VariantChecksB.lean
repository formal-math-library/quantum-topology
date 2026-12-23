import Canon.AlgebraicTopology.CharacteristicClass.Euler
import Canon.Geometry.Manifold.VectorBundle.Tangent
import Canon.Geometry.Manifold.TubularNeighborhood


universe u

open Bundle Set CategoryTheory Opposite TopPair
open scoped Manifold ContDiff Bundle

namespace Bundle

section DiskPair

variable {B : Type u} {F : Type u} {E : B → Type u} [∀ b, NormedAddCommGroup (E b)]
  [TopologicalSpace (TotalSpace F E)]

def diskPairMapOfLEOld {c c' : B → ℝ} (h : ∀ b, c' b ≤ c b) :
    diskPair F E c' ⟶ diskPair F E c :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun p => ⟨p.1, lt_of_lt_of_le p.2 (h p.1.1)⟩,
      continuous_subtype_val.subtype_mk _⟩)
    (TopCat.ofHom ⟨fun q => ⟨⟨q.1.1, lt_of_lt_of_le q.1.2 (h q.1.1.1)⟩, q.2⟩,
      (continuous_subtype_val.comp continuous_subtype_val |>.subtype_mk _).subtype_mk _⟩)
    (by ext; rfl)

theorem diskPairMapOfLEOld_comp_diskPairIncl {c c' : B → ℝ} (h : ∀ b, c' b ≤ c b) :
    diskPairMapOfLEOld h ≫ diskPairIncl F E c = diskPairIncl F E c' := by
  ext <;> rfl

end DiskPair

end Bundle

namespace Manifold

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type u} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type u} [TopologicalSpace G]
  (J : ModelWithCorners ℝ F G) {N : Type u} [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N => TangentSpace J y)]

def IsGeodesicArcOld (x : N) (v : TangentSpace J x) (γ : ℝ → N) : Prop :=
  γ 0 = x ∧
    HasMFDerivWithinAt 𝓘(ℝ) J γ (Icc 0 1) 0 (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v) ∧
    ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |s - t| < δ →
      riemannianEDist J (γ s) (γ t) = ENNReal.ofReal (‖v‖ * |s - t|)

open Classical in
noncomputable def riemannianExpOld (x : N) (v : TangentSpace J x) : N :=
  if h : ∃ γ, IsGeodesicArcOld J x v γ then h.choose 1 else x

noncomputable def normalExpOld (f : M → N) (p : TotalSpace F (NormalBundle I J f)) : N :=
  riemannianExpOld J (f p.1) (OrthogonalComplement.inclusion p).2

variable [IsManifold J 1 N]

noncomputable def normalExpPairMapOld (f : M → N) (c : M → ℝ)
    (hc : ContinuousOn (normalExpOld I J f) (diskBundle F (NormalBundle I J f) c))
    (hM : ∀ p ∈ diskBundle F (NormalBundle I J f) c, p.2 ≠ 0 → normalExpOld I J f p ∉ range f) :
    diskPair F (NormalBundle I J f) c ⟶ complementPair f :=
  TopPair.ofHom (TopCat.ofHom ⟨fun p => normalExpOld I J f p.1, hc.domRestrict⟩)
    (TopCat.ofHom ⟨fun q => ⟨normalExpOld I J f q.1.1, hM q.1.1 q.1.2 q.2⟩,
      (hc.domRestrict.comp continuous_subtype_val).subtype_mk _⟩) (by ext; rfl)

def IsDualClassOld {Λ : Type u} [AddCommGroup Λ] (T : OrdinaryCohomologyWithCup.{u} Λ)
    (f : M → N) {k : ℤ} (u : (T.A k).obj (op (thomPair F (NormalBundle I J f))))
    (u' : (T.A k).obj (op (complementPair f))) : Prop :=
  ∃ (c : M → ℝ) (_ : Continuous c) (_ : ∀ x, 0 < c x)
    (hc : ContinuousOn (normalExpOld I J f) (diskBundle F (NormalBundle I J f) c))
    (hM : ∀ p ∈ diskBundle F (NormalBundle I J f) c, p.2 ≠ 0 → normalExpOld I J f p ∉ range f),
    ((T.A k).map (normalExpPairMapOld I J f c hc hM).op).hom u' =
      ((T.A k).map (diskPairIncl F (NormalBundle I J f) c).op).hom u

end Manifold

namespace Manifold

section Exp

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type u} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {N : Type u} [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N => TangentSpace J y)]

theorem exists_isGeodesicArc_eq_riemannianExp_old (x : N) (v : TangentSpace J x)
    (h : ∃ γ, IsGeodesicArcOld J x v γ) :
    ∃ γ, IsGeodesicArcOld J x v γ ∧ γ 1 = riemannianExpOld J x v :=
  ⟨h.choose, h.choose_spec, by rw [riemannianExpOld, dif_pos h]⟩

end Exp

section Empty

variable {Λ : Type u} [AddCommGroup Λ] (T : OrdinaryCohomologyWithCup.{u} Λ)

theorem subsingleton_of_isEmptyOld (n : ℤ) (X : TopCat.{u}) [IsEmpty X] :
    Subsingleton ((T.A n).obj (op (incl.obj X))) := by
  let Xf : PEmpty.{u + 1} → TopCat.{u} := PEmpty.elim
  have hs : Subsingleton ((T.A n).obj (op (incl.obj (TopCat.of (Σ i, Xf i))))) :=
    ⟨fun a b => (T.additive n PEmpty Xf).1 (funext fun i => i.elim)⟩
  let e : X ≅ TopCat.of (Σ i, Xf i) := TopCat.isoOfHomeo Homeomorph.empty
  exact ((T.A n).mapIso (incl.mapIso e).op).addCommGroupIsoToAddEquiv.symm.toEquiv.subsingleton

theorem injective_j_of_isEmptyOld (P : TopPair.{u}) [IsEmpty P.snd] (k : ℤ) :
    Function.Injective ((T.A k).map (j P).op).hom := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by ring⟩
  have : Subsingleton ((proj₂.op ⋙ incl.op ⋙ T.A n).obj (op P)) :=
    subsingleton_of_isEmptyOld T n P.snd
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨b, rfl⟩ := (T.exact_right n P a).1 ha
  rw [Subsingleton.elim b 0, map_zero]

theorem subsingleton_of_isEmpty_fstOld (P : TopPair.{u}) [IsEmpty P.fst] (k : ℤ) :
    Subsingleton ((T.A k).obj (op P)) := by
  have : IsEmpty P.snd := ⟨fun y => isEmptyElim (P.map y)⟩
  have := subsingleton_of_isEmptyOld T k P.fst
  exact (injective_j_of_isEmptyOld T P k).subsingleton

end Empty

section DualClass

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type u} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type u} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {N : Type u} [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N => TangentSpace J y)] [IsManifold J 1 N]
  {Λ : Type u} [AddCommGroup Λ] (T : OrdinaryCohomologyWithCup.{u} Λ) (f : M → N) {k : ℤ}

theorem isDualClass_neg_old {u : (T.A k).obj (op (thomPair F (NormalBundle I J f)))}
    {u' : (T.A k).obj (op (complementPair f))} (h : IsDualClassOld I J T f u u') :
    IsDualClassOld I J T f (-u) (-u') := by
  obtain ⟨c, hcc, hc, h1, h2, h⟩ := h
  exact ⟨c, hcc, hc, h1, h2, by rw [map_neg, map_neg, h]⟩

theorem IsDualClass.exists_restrict_eq_zero_old
    {u : (T.A k).obj (op (thomPair F (NormalBundle I J f)))} (h : IsDualClassOld I J T f u 0) :
    ∃ c : M → ℝ, (∀ x, 0 < c x) ∧
      ((T.A k).map (diskPairIncl F (NormalBundle I J f) c).op).hom u = 0 := by
  obtain ⟨c, -, hc, h1, h2, h⟩ := h
  exact ⟨c, hc, by rw [← h, map_zero]⟩

theorem isDualClass_of_isEmpty_old [IsEmpty M]
    (u : (T.A k).obj (op (thomPair F (NormalBundle I J f))))
    (u' : (T.A k).obj (op (complementPair f))) : IsDualClassOld I J T f u u' := by
  have : IsEmpty (diskPair F (NormalBundle I J f) (fun _ => 1)).fst :=
    ⟨fun p => isEmptyElim p.1.1⟩
  have := subsingleton_of_isEmpty_fstOld T (diskPair F (NormalBundle I J f) (fun _ => 1)) k
  exact ⟨fun _ => 1, continuous_const, fun _ => one_pos, fun p _ => isEmptyElim p.1,
    fun p _ => (IsEmpty.false p.1).elim, Subsingleton.elim _ _⟩

theorem isDualClass_restrict_old {c c' : M → ℝ} (hle : ∀ x, c' x ≤ c x)
    (hc : ContinuousOn (normalExpOld I J f) (diskBundle F (NormalBundle I J f) c))
    (hM : ∀ p ∈ diskBundle F (NormalBundle I J f) c, p.2 ≠ 0 → normalExpOld I J f p ∉ range f)
    (hc' : ContinuousOn (normalExpOld I J f) (diskBundle F (NormalBundle I J f) c'))
    (hM' : ∀ p ∈ diskBundle F (NormalBundle I J f) c', p.2 ≠ 0 → normalExpOld I J f p ∉ range f)
    {u : (T.A k).obj (op (thomPair F (NormalBundle I J f)))}
    {u' : (T.A k).obj (op (complementPair f))}
    (h : ((T.A k).map (normalExpPairMapOld I J f c hc hM).op).hom u' =
      ((T.A k).map (diskPairIncl F (NormalBundle I J f) c).op).hom u) :
    ((T.A k).map (normalExpPairMapOld I J f c' hc' hM').op).hom u' =
      ((T.A k).map (diskPairIncl F (NormalBundle I J f) c').op).hom u := by
  have e : diskPairMapOfLEOld hle ≫ normalExpPairMapOld I J f c hc hM =
      normalExpPairMapOld I J f c' hc' hM' := by
    ext <;> rfl
  rw [← e, ← diskPairMapOfLEOld_comp_diskPairIncl hle, op_comp, Functor.map_comp, op_comp,
    Functor.map_comp, AddCommGrpCat.hom_comp, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply, h]

theorem isDualClass_add_old {u w : (T.A k).obj (op (thomPair F (NormalBundle I J f)))}
    {u' w' : (T.A k).obj (op (complementPair f))} (hu : IsDualClassOld I J T f u u')
    (hw : IsDualClassOld I J T f w w') : IsDualClassOld I J T f (u + w) (u' + w') := by
  obtain ⟨c, hcc, hc, h1, h2, h⟩ := hu
  obtain ⟨d, hdc, hd, g1, g2, g⟩ := hw
  have hl : ∀ x, min (c x) (d x) ≤ c x := fun x => min_le_left _ _
  have hr : ∀ x, min (c x) (d x) ≤ d x := fun x => min_le_right _ _
  have m1 : ContinuousOn (normalExpOld I J f)
      (diskBundle F (NormalBundle I J f) fun x => min (c x) (d x)) :=
    h1.mono fun p hp => lt_of_lt_of_le hp (hl p.1)
  have m2 : ∀ p ∈ diskBundle F (NormalBundle I J f) (fun x => min (c x) (d x)), p.2 ≠ 0 →
      normalExpOld I J f p ∉ range f :=
    fun p hp => h2 p (lt_of_lt_of_le hp (hl p.1))
  refine ⟨fun x => min (c x) (d x), hcc.min hdc, fun x => lt_min (hc x) (hd x), m1, m2, ?_⟩
  rw [map_add, map_add, isDualClass_restrict_old T f hl h1 h2 m1 m2 h,
    isDualClass_restrict_old T f hr g1 g2 m1 m2 g]

end DualClass

end Manifold

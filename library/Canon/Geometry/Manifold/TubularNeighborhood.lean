import Canon.AlgebraicTopology.CharacteristicClass.Euler
import Canon.Geometry.Manifold.VectorBundle.Tangent


universe u

open Bundle Set CategoryTheory Opposite TopPair
open scoped Manifold ContDiff Bundle

namespace Bundle

def diskBundle {B : Type*} (F : Type*) (E : B → Type*) [∀ b, Norm (E b)] (c : B → ℝ) :
    Set (TotalSpace F E) :=
  {p | ‖p.2‖ < c p.1}

variable {B : Type u} (F : Type u) (E : B → Type u) [∀ b, NormedAddCommGroup (E b)]
  [TopologicalSpace (TotalSpace F E)]

abbrev diskPair (c : B → ℝ) : TopPair.{u} :=
  TopPair.ofSubset (X := TopCat.of (diskBundle F E c)) {p | p.1.2 ≠ 0}

def diskPairIncl (c : B → ℝ) : diskPair F E c ⟶ thomPair F E :=
  TopPair.ofHom (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
    (TopCat.ofHom ⟨fun q => ⟨q.1.1, q.2⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩) (by ext; rfl)

end Bundle

namespace Manifold

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type u} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type u} [TopologicalSpace G]
  (J : ModelWithCorners ℝ F G) {N : Type u} [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N => TangentSpace J y)]

def IsGeodesicArc [IsManifold J ∞ N]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N => TangentSpace J y)] [T2Space N]
    [BoundarylessManifold J N] (x : N) (v : TangentSpace J x) (γ : ℝ → N) : Prop :=
  γ 0 = x ∧
    HasMFDerivWithinAt 𝓘(ℝ) J γ (Icc 0 1) 0 (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v) ∧
    ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |s - t| < δ →
      riemannianEDist J (γ s) (γ t) = ENNReal.ofReal (‖v‖ * |s - t|)

open Classical in
noncomputable def riemannianExp [IsManifold J ∞ N]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N => TangentSpace J y)] [T2Space N]
    [BoundarylessManifold J N] (x : N) (v : TangentSpace J x) : N :=
  if h : ∃ γ, IsGeodesicArc J x v γ then h.choose 1 else x

noncomputable def normalExp [IsManifold J ∞ N]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N => TangentSpace J y)] [T2Space N]
    [BoundarylessManifold J N] (f : M → N) (p : TotalSpace F (NormalBundle I J f)) : N :=
  riemannianExp J (f p.1) (OrthogonalComplement.inclusion p).2

abbrev complementPair {A X : Type u} [TopologicalSpace A] (f : X → A) : TopPair.{u} :=
  TopPair.ofSubset (X := TopCat.of A) (range f)ᶜ

noncomputable def normalExpPairMap [IsManifold J ∞ N]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N => TangentSpace J y)] [T2Space N]
    [BoundarylessManifold J N] (f : M → N) (c : M → ℝ)
    (hc : ContinuousOn (normalExp I J f) (diskBundle F (NormalBundle I J f) c))
    (hM : ∀ p ∈ diskBundle F (NormalBundle I J f) c, p.2 ≠ 0 → normalExp I J f p ∉ range f) :
    diskPair F (NormalBundle I J f) c ⟶ complementPair f :=
  TopPair.ofHom (TopCat.ofHom ⟨fun p => normalExp I J f p.1, hc.domRestrict⟩)
    (TopCat.ofHom ⟨fun q => ⟨normalExp I J f q.1.1, hM q.1.1 q.1.2 q.2⟩,
      (hc.domRestrict.comp continuous_subtype_val).subtype_mk _⟩) (by ext; rfl)

def IsDualClass [IsManifold J ∞ N]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N => TangentSpace J y)] [T2Space N]
    [BoundarylessManifold J N] {Λ : Type u} [AddCommGroup Λ] (T : OrdinaryCohomologyWithCup.{u} Λ)
    (f : M → N) {k : ℤ} (u : (T.A k).obj (op (thomPair F (NormalBundle I J f))))
    (u' : (T.A k).obj (op (complementPair f))) : Prop :=
  ∃ (c : M → ℝ) (_ : Continuous c) (_ : ∀ x, 0 < c x)
    (hc : ContinuousOn (normalExp I J f) (diskBundle F (NormalBundle I J f) c))
    (hM : ∀ p ∈ diskBundle F (NormalBundle I J f) c, p.2 ≠ 0 → normalExp I J f p ∉ range f),
    ((T.A k).map (normalExpPairMap I J f c hc hM).op).hom u' =
      ((T.A k).map (diskPairIncl F (NormalBundle I J f) c).op).hom u

def poincareDual {Λ : Type u} [AddCommGroup Λ] (T : OrdinaryCohomologyWithCup.{u} Λ)
    {A X : Type u} [TopologicalSpace A] (f : X → A) {k : ℤ}
    (u' : (T.A k).obj (op (complementPair f))) : (T.A k).obj (op (incl.obj (TopCat.of A))) :=
  ((T.A k).map (j (complementPair f)).op).hom u'

variable {E' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type u}
  [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') {M' : Type u} [TopologicalSpace M']
  [ChartedSpace H' M']

noncomputable def prodRiemannianMetric (g : RiemannianMetric (fun x : M => TangentSpace I x))
    (g' : RiemannianMetric (fun y : M' => TangentSpace I' y)) :
    RiemannianMetric (fun p : M × M' => TangentSpace (I.prod I') p) where
  inner p := ((@id (E →L[ℝ] E →L[ℝ] ℝ) (g.inner p.1)).bilinearComp (ContinuousLinearMap.fst ℝ E E')
      (ContinuousLinearMap.fst ℝ E E') + (@id (E' →L[ℝ] E' →L[ℝ] ℝ) (g'.inner p.2)).bilinearComp
      (ContinuousLinearMap.snd ℝ E E') (ContinuousLinearMap.snd ℝ E E') :
    E × E' →L[ℝ] E × E' →L[ℝ] ℝ)
  symm p v w := by
    obtain ⟨a, b⟩ := v
    obtain ⟨a', b'⟩ := w
    change g.inner p.1 a a' + g'.inner p.2 b b' = g.inner p.1 a' a + g'.inner p.2 b' b
    rw [g.symm p.1 a a', g'.symm p.2 b b']
  pos p v hv := by
    obtain ⟨a, b⟩ := v
    change 0 < g.inner p.1 a a + g'.inner p.2 b b
    rcases eq_or_ne (α := TangentSpace I p.1) a 0 with h | ha
    · have hb : (b : TangentSpace I' p.2) ≠ 0 := fun hb => hv (by rw [h, hb]; rfl)
      rw [h]
      simp only [map_zero, zero_add]
      exact g'.pos p.2 b hb
    · rcases eq_or_ne (α := TangentSpace I' p.2) b 0 with h | hb
      · rw [h]
        simp only [map_zero, add_zero]
        exact g.pos p.1 a ha
      · linarith [g.pos p.1 a ha, g'.pos p.2 b hb]
  continuousAt p := by
    change ContinuousAt (fun v : E × E' => (@id (E →L[ℝ] E →L[ℝ] ℝ) (g.inner p.1)) v.1 v.1 +
      (@id (E' →L[ℝ] E' →L[ℝ] ℝ) (g'.inner p.2)) v.2 v.2) 0
    fun_prop
  isVonNBounded p := by
    have h1 : Bornology.IsBounded {a : E | g.inner p.1 a a < 1} :=
      (NormedSpace.isVonNBounded_iff ℝ (E := E)).1 (g.isVonNBounded p.1)
    have h2 : Bornology.IsBounded {b : E' | g'.inner p.2 b b < 1} :=
      (NormedSpace.isVonNBounded_iff ℝ (E := E')).1 (g'.isVonNBounded p.2)
    refine (NormedSpace.isVonNBounded_iff ℝ (E := E × E')).2 ((h1.prod h2).subset ?_)
    rintro ⟨a, b⟩ (hv : g.inner p.1 a a + g'.inner p.2 b b < 1)
    have n1 : 0 ≤ g.inner p.1 a a :=
      (eq_or_ne (α := TangentSpace I p.1) a 0).elim
      (fun h => by rw [h]; simp only [map_zero, le_refl])
      (fun h => (g.pos _ _ h).le)
    have n2 : 0 ≤ g'.inner p.2 b b :=
      (eq_or_ne (α := TangentSpace I' p.2) b 0).elim
      (fun h => by rw [h]; simp only [map_zero, le_refl])
      (fun h => (g'.pos _ _ h).le)
    exact ⟨show g.inner p.1 a a < 1 by linarith, show g'.inner p.2 b b < 1 by linarith⟩

end Manifold

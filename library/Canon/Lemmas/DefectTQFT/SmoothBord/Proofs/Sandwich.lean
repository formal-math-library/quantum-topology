/-
Triangulations of a bordism have one value between two others.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.BallMove.Invariance
import Canon.Lemmas.DefectTQFT.SmoothBord.NumberedDual
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.CommonCoordinates
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.DualGluing
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.MiddleOrder
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.MiddlePart
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.TransportedDual
import Canon.Lemmas.DefectTQFT.SmoothBord.SmoothedExistence

/-!
# Two triangulations of a bordism between two others

A monoidal functor that takes one value on the two balls of each Pachner move takes one value on the
duals of any two triangulations of a bordism once triangulated bordisms with full ends are glued to
both sides.

## Main results

* `DefectTQFT.SmoothedBordism.AreNumbered.exists_areLinked`: the smoothed coordinates of two
  triangulations that differ in the middle part are linked.
* `DefectTQFT.SmoothedBordism.map_dual_eq`: the values.
-/

open CategoryTheory hiding Injective
open Set Filter Topology Function
open Manifold (AreLinked)
open scoped Manifold ContDiff

namespace DefectTQFT.SmoothedBordism

universe u v w

variable {m : ℕ} {X Y : BordismB.ClosedOrientedManifold m}
  {s : SmoothedTriangulation X} {t : SmoothedTriangulation Y}

/-- Near the ends the smoothed coordinates with common numbers agree. -/
theorem AreNumbered.eventually_eq {W : BordismB X Y} {u u' : SmoothedBordism W s t} {N : ℕ}
    {e : Fin u.toTriangulation.numVertices → Fin N}
    {e' : Fin u'.toTriangulation.numVertices → Fin N} (h : u.AreNumbered u' e e') :
    ∀ᶠ y in 𝓝ˢ ((𝓡∂ (m + 1)).boundary W.carrier), extend e' (u'.coord y) (0 : Fin N → ℝ) =
      extend e (u.coord y) 0 ∧
        ∀ v, v ∉ range u.inVertex → v ∉ range u.outVertex → u.coord y v = 0 := by
  have key {Z : BordismB.ClosedOrientedManifold m} {n : ℕ} {r : Z.carrier → Fin n → ℝ}
      {c : EuclideanHalfSpace 1 × Z.carrier → W.carrier}
      (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c)
      {a : Fin n → Fin u.toTriangulation.numVertices}
      {a' : Fin n → Fin u'.toTriangulation.numVertices} (ha : Injective a) (ha' : Injective a')
      (hea : ∀ v, e (a v) = e' (a' v))
      (h₁ : ∃ δ : ℝ, 0 < δ ∧ ∀ p, p.1.1 0 < δ → u.coord (c p) = extend a (r p.2) 0)
      (h₂ : ∃ δ : ℝ, 0 < δ ∧ ∀ p, p.1.1 0 < δ → u'.coord (c p) = extend a' (r p.2) 0)
      {p : EuclideanHalfSpace 1 × Z.carrier} (hp : p.1.1 0 = 0) :
      ∀ᶠ y in 𝓝 (c p), extend e' (u'.coord y) (0 : Fin N → ℝ) = extend e (u.coord y) 0 ∧
        ∀ v ∉ range a, u.coord y v = 0 := by
    obtain ⟨δ₁, hδ₁, h₁⟩ := h₁
    obtain ⟨δ₂, hδ₂, h₂⟩ := h₂
    have hlt : ∀ᶠ q : EuclideanHalfSpace 1 × Z.carrier in 𝓝 p, q.1.1 0 < min δ₁ δ₂ := by
      have : Continuous fun q : EuclideanHalfSpace 1 × Z.carrier => q.1.1 0 := by fun_prop
      exact this.continuousAt.eventually_lt_const (hp.trans_lt (lt_min hδ₁ hδ₂))
    refine hc.isOpenMap.nhds_le p (hlt.mono fun q hq => ?_)
    have h3 := h₁ q (hq.trans_le (min_le_left _ _))
    have h4 := h₂ q (hq.trans_le (min_le_right _ _))
    refine ⟨?_, fun v hv => by rw [h3, extend_apply' _ _ _ hv, Pi.zero_apply]⟩
    rw [h3, h4]
    exact (ha'.extend_comp h.injective' _ _).symm.trans ((congrArg (extend · _ _)
      (funext hea).symm).trans (ha.extend_comp h.injective _ _))
  refine eventually_nhdsSet_iff_forall.2 fun x hx => ?_
  rcases W.boundary_eq.le hx with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · exact (key W.isLocalDiffeomorph_inCollar u.strictMono_inVertex.injective
      u'.strictMono_inVertex.injective h.inVertex u.isSmoothed.exists_inCollar
      u'.isSmoothed.exists_inCollar hp).mono fun y hy => ⟨hy.1, fun v hv _ => hy.2 v hv⟩
  · exact (key W.isLocalDiffeomorph_outCollar u.strictMono_outVertex.injective
      u'.strictMono_outVertex.injective h.outVertex u.isSmoothed.exists_outCollar
      u'.isSmoothed.exists_outCollar hp).mono fun y hy => ⟨hy.1, fun v _ hv => hy.2 v hv⟩

theorem areNumbered_self {W : BordismB X Y} (u : SmoothedBordism W s t) :
    u.AreNumbered u id id where
  injective := injective_id
  injective' := injective_id
  strictMonoOn _ _ := strictMono_id.strictMonoOn _
  strictMonoOn' _ _ := strictMono_id.strictMonoOn _
  inVertex _ := rfl
  outVertex _ := rfl
  strictMono_inVertex := u.strictMono_inVertex
  strictMono_outVertex := u.strictMono_outVertex

section Middle

variable {A : BordismB X X} {W G V : BordismB X Y} {B : BordismB Y Y} {j₁ : A.carrier → G.carrier}
  {j₂ : W.carrier → G.carrier} {k₁ : G.carrier → V.carrier} {k₂ : B.carrier → V.carrier}
  {a : SmoothedBordism A s s} {b : SmoothedBordism B t t} {μ μ' : SmoothedBordism W s t}
  {u u' : SmoothedBordism G s t} {w w' : SmoothedBordism V s t}
  {g₁ : Fin a.toTriangulation.numVertices → Fin u.toTriangulation.numVertices}
  {g₂ : Fin μ.toTriangulation.numVertices → Fin u.toTriangulation.numVertices}
  {h₁ : Fin u.toTriangulation.numVertices → Fin w.toTriangulation.numVertices}
  {h₂ : Fin b.toTriangulation.numVertices → Fin w.toTriangulation.numVertices}
  {g₁' : Fin a.toTriangulation.numVertices → Fin u'.toTriangulation.numVertices}
  {g₂' : Fin μ'.toTriangulation.numVertices → Fin u'.toTriangulation.numVertices}
  {h₁' : Fin u'.toTriangulation.numVertices → Fin w'.toTriangulation.numVertices}
  {h₂' : Fin b.toTriangulation.numVertices → Fin w'.toTriangulation.numVertices}

/-- **Two triangulations of the middle part** of a bordism that is glued from three, the outer two
with full ends, have linked smoothed coordinates. -/
theorem AreNumbered.exists_areLinked {n : ℕ} {f : Fin μ.toTriangulation.numVertices → Fin n}
    {f' : Fin μ'.toTriangulation.numVertices → Fin n} (E : μ.AreNumbered μ' f f')
    (hG : BordismB.IsGluing A W G j₁ j₂) (hV : BordismB.IsGluing G B V k₁ k₂)
    (hu : u.IsGlued a μ j₁ j₂ g₁ g₂) (hw : w.IsGlued u b k₁ k₂ h₁ h₂)
    (hu' : u'.IsGlued a μ' j₁ j₂ g₁' g₂') (hw' : w'.IsGlued u' b k₁ k₂ h₁' h₂')
    (ha : a.toBordismTriangulation.IsFull) (hb : b.toBordismTriangulation.IsFull) :
    ∃ (N : ℕ) (e : Fin w.toTriangulation.numVertices → Fin N)
      (e' : Fin w'.toTriangulation.numVertices → Fin N), w.AreNumbered w' e e' ∧
      AreLinked (𝓡∂ (m + 1)) ((𝓡∂ (m + 1)).interior V.carrier)
        (fun x => extend e (w.coord x) (0 : Fin N → ℝ)) fun x => extend e' (w'.coord x) 0 := by
  obtain ⟨N₁, f₁, f₂, e₁, e₁', hf₁, -, E₁, h1, -, h1', -, -⟩ :=
    AreNumbered.exists_glued hu hu' a.areNumbered_self E
  obtain ⟨N, p₁, p₂, e, e', hp₁, hp₂, E₂, h2, h3, h2', h3', -⟩ :=
    AreNumbered.exists_glued hw hw' E₁ b.areNumbered_self
  refine ⟨N, e, e', E₂, ?_⟩
  have h3 (v) : e (h₂ v) = p₂ v := h3 v
  have h3' (v) : e' (h₂' v) = p₂ v := h3' v
  have hg (v) : e (h₁ (g₁ v)) = p₁ (f₁ v) := (h2 _).trans (congrArg p₁ (h1 v))
  have hg' (v) : e' (h₁' (g₁' v)) = p₁ (f₁ v) := (h2' _).trans (congrArg p₁ (h1' v))
  let J : Set (Fin N) := {n | (∃ p ∉ range a.outVertex, p₁ (f₁ p) = n) ∨
    ∃ p ∉ range b.inVertex, p₂ p = n}
  have hJ (v) : e v ∈ J ↔ v ∉ range fun q => h₁ (g₂ q) := by
    rw [← hu.mem_iff_notMem_range hw v]
    simp only [J, mem_ofPred_eq, ← hg, ← h3, E₂.injective.eq_iff]
  have hJ' (v) : e' v ∈ J ↔ v ∉ range fun q => h₁' (g₂' q) := by
    rw [← hu'.mem_iff_notMem_range hw' v]
    simp only [J, mem_ofPred_eq, ← hg', ← h3', E₂.injective'.eq_iff]
  have hε : 0 < smoothingError m := by unfold smoothingError; positivity
  refine w.isOfClass.areLinked_of_coordinatesIn_eq w'.isOfClass hε (by
    rw [finrank_euclideanSpace_fin]
    exact_mod_cast smoothingError_mul_le (m := m) le_rfl) E₂.injective
    E₂.injective' (R := range fun x => k₁ (j₂ x)) (J := J)
    (isCompact_range (hV.1.1.comp hG.1.2)).isClosed (fun y hy => ?_) (fun c _ hc => ?_)
    (fun c _ hc => ?_) (fun c hc hcJ => ?_) (fun c hc hcJ => ?_) w.biUnion_simplex_eq_boundary.symm
    w.isSmoothed.toIsSmoothed w'.isSmoothed.toIsSmoothed ?_ ?_
  · have hext {n₁ n₂ : ℕ} {g : Fin n₁ → Fin n₂} (hg : Injective g) {e : Fin n₂ → Fin N}
        (he : Injective e) {p : Fin n₁ → Fin N} (h : ∀ v, e (g v) = p v) (c : Fin n₁ → ℝ) :
        extend e (extend g c (0 : Fin n₂ → ℝ)) (0 : Fin N → ℝ) = extend p c 0 :=
      (hg.extend_comp he c 0).symm.trans
        (congrArg (fun f => extend f c (0 : Fin N → ℝ)) (funext h))
    rw [TriangulationB.coordinatesIn, TriangulationB.coordinatesIn]
    rcases hV.2.2.1.1.ge (mem_univ y) with ⟨z, rfl⟩ | ⟨x, rfl⟩
    · rcases hG.2.2.1.1.ge (mem_univ z) with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · have hg₁ := hu.isAmalgam.strictMono₀.injective
        have hg₁' := hu'.isAmalgam.strictMono₀.injective
        have hh₁ := hw.isAmalgam.strictMono₀.injective
        have hh₁' := hw'.isAmalgam.strictMono₀.injective
        rw [hw.coordinates_left, hw'.coordinates_left, hu.coordinates_left, hu'.coordinates_left,
          hext hh₁ E₂.injective (p := e ∘ h₁) fun _ => rfl,
          hext hh₁' E₂.injective' (p := e' ∘ h₁') fun _ => rfl,
          hext hg₁ (E₂.injective.comp hh₁) hg, hext hg₁' (E₂.injective'.comp hh₁') hg']
      · exact absurd ⟨x, rfl⟩ hy
    · rw [hw.coordinates_right, hw'.coordinates_right,
        hext hw.isAmalgam.strictMono₁.injective E₂.injective h3,
        hext hw'.isAmalgam.strictMono₁.injective E₂.injective' h3']
  · exact hu.disjoint_middle hw fun v hv => (hJ v).1 (hc v hv)
  · exact hu'.disjoint_middle hw' fun v hv => (hJ' v).1 (hc v hv)
  · push Not at hcJ
    obtain ⟨v, hv, hvJ⟩ := hcJ
    obtain ⟨q, rfl⟩ := not_not.1 (mt (hJ v).2 hvJ)
    exact hu.subset_interior hw ha hb hc hv
  · push Not at hcJ
    obtain ⟨v, hv, hvJ⟩ := hcJ
    obtain ⟨q, rfl⟩ := not_not.1 (mt (hJ' v).2 hvJ)
    exact hu'.subset_interior hw' ha hb hc hv
  · refine E₂.eventually_eq.mono fun y hy v hv => hy.2 v ?_ ?_
    · rintro ⟨z, rfl⟩
      exact hv (.inl ⟨a.inVertex z, fun ⟨x, hx⟩ => ha.ne z x hx.symm, by
        rw [hw.inVertex, hu.inVertex, hg]⟩)
    · rintro ⟨z, rfl⟩
      exact hv (.inr ⟨b.outVertex z, fun ⟨x, hx⟩ => hb.ne x z hx, by rw [hw.outVertex, h3]⟩)
  · exact E₂.eventually_eq.mono fun y hy => hy.1

end Middle

section Value

variable {A : BordismB X X} {W W' : BordismB X Y} {B : BordismB Y Y} {a : SmoothedBordism A s s}
  {b : SmoothedBordism B t t} (ha : a.toBordismTriangulation.IsFull)
  (hb : b.toBordismTriangulation.IsFull) {L : Fin (m + 2) → Type u} {Λ : DualLabels L}
  {F : (adjacencyLevel.{u} (m + 1)).Maps L} {hΛ : Λ.HasDualModels F} {C : Type v} [Category.{w} C]
  [MonoidalCategory C] {Z : DecoratedClosed F ⥤ C} [Z.Monoidal] (hZ : DualLabels.IsInvariant hΛ Z)

include hZ in
/-- Two triangulations have one value if their smoothed coordinates with common numbers are
linked. -/
theorem AreNumbered.map_dual_eq_of_areLinked {u u' : SmoothedBordism W s t} {N : ℕ}
    {e : Fin u.toTriangulation.numVertices → Fin N}
    {e' : Fin u'.toTriangulation.numVertices → Fin N} (E : u.AreNumbered u' e e')
    (h : AreLinked (𝓡∂ (m + 1)) ((𝓡∂ (m + 1)).interior W.carrier)
      (fun x => extend e (u.coord x) (0 : Fin N → ℝ)) fun x => extend e' (u'.coord x) 0) :
    Z.map (u.dual hΛ).toHom = Z.map (u'.dual hΛ).toHom := by
  have h₁ := u.isTransverseFamily_extend E.injective E.strictMono_inVertex E.strictMono_outVertex
  have h₂ := u'.isTransverseFamily_extend E.symm.injective E.symm.strictMono_inVertex
    E.symm.strictMono_outVertex
  have hpos {u : SmoothedBordism W s t} {e : Fin u.toTriangulation.numVertices → Fin N}
      (he : Injective e) (x : W.carrier) : ∃ i, 0 < extend e (u.coord x) (0 : Fin N → ℝ) i := by
    obtain ⟨v, hv⟩ := u.exists_pos x
    exact ⟨e v, by rwa [he.extend_apply]⟩
  rw [u.toHom_dual_extend hΛ E.injective E.strictMonoOn h₁,
    u'.toHom_dual_extend hΛ E.injective' E.strictMonoOn' h₂]
  exact IsExchangeInvariant.map_dual_eq
    (hZ.isExchangeInvariant W (s.isTransverseAt _) (t.isTransverseAt _)) h₁ h₂
    (u.contMDiff_extend E.injective) (u'.contMDiff_extend E.injective')
    (u.isSmoothable_extend E.injective) (hpos E.injective) (hpos E.injective') h

include ha hb hZ

/-- Two triangulations with common numbers have one value between two others. -/
theorem AreNumbered.map_dual_eq {μ μ' : SmoothedBordism W s t} {n : ℕ}
    {f : Fin μ.toTriangulation.numVertices → Fin n}
    {f' : Fin μ'.toTriangulation.numVertices → Fin n} (E : μ.AreNumbered μ' f f') :
    Z.map (((a.dual hΛ).toHom ≫ (μ.dual hΛ).toHom) ≫ (b.dual hΛ).toHom) =
      Z.map (((a.dual hΛ).toHom ≫ (μ'.dual hΛ).toHom) ≫ (b.dual hΛ).toHom) := by
  obtain ⟨G, j₁, j₂, hG⟩ := BordismB.exists_isGluing A W
  obtain ⟨V, k₁, k₂, hV⟩ := BordismB.exists_isGluing G B
  obtain ⟨u, g₁, g₂, hu⟩ := exists_isGlued hG a μ (.inl ha)
  obtain ⟨w, h₁, h₂, hw⟩ := exists_isGlued hV u b (.inr hb)
  obtain ⟨u', g₁', g₂', hu'⟩ := exists_isGlued hG a μ' (.inl ha)
  obtain ⟨w', h₁', h₂', hw'⟩ := exists_isGlued hV u' b (.inr hb)
  obtain ⟨N, e, e', hE, hlink⟩ := E.exists_areLinked hG hV hu hw hu' hw' ha hb
  rw [← hu.toHom_dual hG hΛ, ← hu'.toHom_dual hG hΛ, ← hw.toHom_dual hV hΛ, ← hw'.toHom_dual hV hΛ]
  exact hE.map_dual_eq_of_areLinked hZ hlink

/-- **Two triangulations of a bordism** with full ends have one value between two others. -/
theorem map_dual_eq (μ : SmoothedBordism W s t) (μ' : SmoothedBordism W' s t)
    (hμ : μ.toBordismTriangulation.IsFull) (hμ' : μ'.toBordismTriangulation.IsFull)
    (hW : @Eq (X ⟶ Y) (BordismB.Hom.mk W) (BordismB.Hom.mk W')) :
    Z.map (((a.dual hΛ).toHom ≫ (μ.dual hΛ).toHom) ≫ (b.dual hΛ).toHom) =
      Z.map (((a.dual hΛ).toHom ≫ (μ'.dual hΛ).toHom) ≫ (b.dual hΛ).toHom) := by
  obtain ⟨Φ, hΦ, hin, hout⟩ := BordismB.Hom.mk_eq_mk_iff.1 hW
  rw [← μ.toHom_dual_transport hμ Φ hin hout 1 μ.strictMono_inVertex μ.strictMono_outVertex hΦ
    fun _ _ _ _ _ _ h => h]
  generalize hν : μ.transport hμ Φ hin hout 1 μ.strictMono_inVertex μ.strictMono_outVertex = ν
  have hν : ν.toBordismTriangulation.IsFull := hν ▸ μ.isFull_transport hμ Φ hin hout 1 _ _
  obtain ⟨μ₁, e, he, hin, hout, N, f, f₁, E⟩ := ν.exists_areNumbered hν
    (le_max_left _ μ'.toTriangulation.numVertices)
  obtain ⟨μ₁', e', he', hin', hout', N', f', f₁', E'⟩ := μ'.exists_areNumbered hμ'
    (le_max_right ν.toTriangulation.numVertices _)
  refine (E.map_dual_eq ha hb hZ).trans (Eq.trans ?_ (E'.map_dual_eq ha hb hZ).symm)
  exact AreNumbered.map_dual_eq (f := e) (f' := e') ha hb hZ
    { injective := he.injective
      injective' := he'.injective
      strictMonoOn := fun c _ => he.strictMonoOn c
      strictMonoOn' := fun c _ => he'.strictMonoOn c
      inVertex := fun v => Fin.ext ((hin v).trans (hin' v).symm)
      outVertex := fun v => Fin.ext ((hout v).trans (hout' v).symm)
      strictMono_inVertex := he.comp μ₁.strictMono_inVertex
      strictMono_outVertex := he.comp μ₁.strictMono_outVertex }

end Value

end DefectTQFT.SmoothedBordism

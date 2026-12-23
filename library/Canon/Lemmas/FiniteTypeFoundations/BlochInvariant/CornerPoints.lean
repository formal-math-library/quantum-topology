/-
The points at infinity of the corners of an idealization as a map of the vertices.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.CompletedLift
import Canon.Lemmas.GroupTheory.EquivariantExtension
import Canon.Lemmas.Hyperbolic.CuspidalLifts
import Canon.Lemmas.Hyperbolic.CuspidalNeighbourhoods
import Canon.Lemmas.Hyperbolic.InfinityStabiliser
import Canon.Lemmas.Triangulation.OrderedGluingCycle

/-!
# The points of the corners as a map of the vertices

The elements of the group that glue the lifted triangles of an idealization also glue the lifts
completed at the corners. Hence the points at infinity of the corners are the values of an
equivariant map at the corners over hyperbolic space, and the parabolic fixed points at the others.
Conversely completed lifts and such a map give an idealization.

## Main definitions and results

* `Hyperbolic.IdealizationData.exists_translate_vertex_eq`
* `Hyperbolic.IdealizationData.exists_vertexMap`
* `Hyperbolic.IdealizationData.ofVertexMap`
-/

noncomputable section

open Set Filter Topology
open scoped MatrixGroups OnePoint

namespace Hyperbolic

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- Translations compose. -/
theorem CuspidalHalfSpace.translate_translate {g g' : SL(2, ℂ)} (hg : moebius g ∈ Γ)
    (hg' : moebius g' ∈ Γ) (x : CuspidalHalfSpace Γ) :
    translate g' hg' (translate g hg x) =
      translate (g' * g) (by rw [map_mul]; exact Γ.mul_mem hg' hg) x := by
  rcases x with x | p
  · exact congrArg Sum.inl (mul_smul g' g x).symm
  · exact congrArg Sum.inr (Subtype.ext (moebiusAtInfinity_mul g' g p.1).symm)

/-- The point at infinity given to a point of the enlarged space by a map `ψ`: `ψ x` at a point of
hyperbolic space, and a parabolic fixed point itself at that point. -/
def CuspidalHalfSpace.idealPoint (ψ : UpperHalfSpace → OnePoint ℂ) :
    CuspidalHalfSpace Γ → OnePoint ℂ
  | Sum.inl x => ψ x
  | Sum.inr p => p.1

/-- An equivariant map gives translated points at infinity to translates. -/
theorem CuspidalHalfSpace.idealPoint_translate {ψ : UpperHalfSpace → OnePoint ℂ} {g : SL(2, ℂ)}
    (hg : moebius g ∈ Γ) (hψ : ∀ x, ψ (moebius g x) = moebiusAtInfinity g (ψ x))
    (x : CuspidalHalfSpace Γ) :
    idealPoint ψ (translate g hg x) = moebiusAtInfinity g (idealPoint ψ x) := by
  rcases x with x | p
  exacts [hψ x, rfl]

/-- The point of hyperbolic space that a point of the enlarged space is; at a parabolic fixed point
the value is not used. -/
def CuspidalHalfSpace.toPoint (x : CuspidalHalfSpace Γ) : UpperHalfSpace :=
  Sum.elim id (fun _ => UpperHalfSpace.mk 0 1 one_pos) x

/-- It is this point. -/
theorem CuspidalHalfSpace.ofPoint_toPoint {x : CuspidalHalfSpace Γ} (hx : x ∈ range ofPoint) :
    ofPoint x.toPoint = x := by
  obtain ⟨x, rfl⟩ := hx
  rfl

namespace IdealizationData

variable {K : OrderedGluing} {φ : K.Space → CuspCompactification Γ} (D : IdealizationData Γ K φ)
  {L : Fin K.numTet → C(stdSimplex ℝ (Fin 4), CuspidalHalfSpace Γ)}

/-- The gluing elements carry the closed lifts of paired triangles to each other. -/
theorem exists_translate_eq (hL : ∀ t x, (∀ i, x ≠ stdSimplex.vertex i) →
      L t x = CuspidalHalfSpace.ofPoint (D.lift t x)) (f : Fin K.numTet × Fin 4) :
    ∃ (g : SL(2, ℂ)) (hg : moebius g ∈ Γ),
      (∀ x : stdSimplex ℝ (Fin 3), CuspidalHalfSpace.translate g hg
        (L f.1 (stdSimplex.map f.2.succAbove x)) =
          L (K.partner f).1 (stdSimplex.map (K.partner f).2.succAbove x)) ∧
      ∀ j, moebiusAtInfinity g (D.point f.1 (f.2.succAbove j)) =
        D.point (K.partner f).1 ((K.partner f).2.succAbove j) := by
  obtain ⟨g, hg, hgl, hgp⟩ := D.exists_glue f
  have hmap (i : Fin 4) : Continuous (stdSimplex.map (S := ℝ) i.succAbove) :=
    stdSimplex.continuous_map _
  refine ⟨g, hg, congrFun (Continuous.ext_on (stdSimplex.dense_ne_vertex 1)
    ((map_continuous _).comp ((map_continuous _).comp (hmap f.2)))
    ((map_continuous _).comp (hmap (K.partner f).2)) fun x hx => ?_), hgp⟩
  have hne (i : Fin 4) := stdSimplex.map_ne_vertex (Fin.succAbove_right_injective (p := i)) hx
  show CuspidalHalfSpace.translate g hg (L f.1 _) = L (K.partner f).1 _
  rw [hL _ _ (hne f.2), hL _ _ (hne (K.partner f).2), CuspidalHalfSpace.translate_ofPoint, hgl x hx]

/-- Corners with one image in the glued space are translates, with their points at infinity. -/
theorem exists_translate_vertex_eq (hL : ∀ t x, (∀ i, x ≠ stdSimplex.vertex i) →
      L t x = CuspidalHalfSpace.ofPoint (D.lift t x)) {t t' : Fin K.numTet} {i i' : Fin 4}
    (h : K.toSpace t (stdSimplex.vertex i) = K.toSpace t' (stdSimplex.vertex i')) :
    ∃ (g : SL(2, ℂ)) (hg : moebius g ∈ Γ),
      CuspidalHalfSpace.translate g hg (L t (stdSimplex.vertex i)) = L t' (stdSimplex.vertex i') ∧
        moebiusAtInfinity g (D.point t i) = D.point t' i' := by
  suffices H : ∀ b, Relation.ReflTransGen K.GlueStep (t, stdSimplex.vertex i) b →
      ∃ j, b.2 = stdSimplex.vertex j ∧ ∃ (g : SL(2, ℂ)) (hg : moebius g ∈ Γ),
        CuspidalHalfSpace.translate g hg (L t (stdSimplex.vertex i)) =
          L b.1 (stdSimplex.vertex j) ∧ moebiusAtInfinity g (D.point t i) = D.point b.1 j by
    obtain ⟨j, hj, h⟩ := H _ (OrderedGluing.toSpace_eq_toSpace_iff.1 h)
    exact stdSimplex.vertex_injective hj ▸ h
  intro b hb
  induction hb with
  | refl => exact ⟨i, rfl, 1, by simp [Γ.one_mem],
      CuspidalHalfSpace.translate_eq_self _ (map_one _) _, moebiusAtInfinity_one _⟩
  | @tail b c _ hbc ih =>
    obtain ⟨j, hj, g, hg, hgL, hgp⟩ := ih
    obtain ⟨s, hs, hc, hsc⟩ := hbc
    obtain ⟨n, rfl⟩ := Fin.exists_succAbove_eq (show j ≠ s by rintro rfl; simp [hj] at hs)
    obtain ⟨g', hg', hgL', hgp'⟩ := D.exists_translate_eq hL (b.1, s)
    refine ⟨(K.partner (b.1, s)).2.succAbove n, stdSimplex.eq_vertex_iff.2 ?_, g' * g,
      by rw [map_mul]; exact Γ.mul_mem hg' hg, ?_, ?_⟩
    · exact (hsc n).trans (by simp [hj])
    · rw [← CuspidalHalfSpace.translate_translate hg hg', hgL, hc]
      simpa using hgL' (stdSimplex.vertex n)
    · rw [moebiusAtInfinity_mul, hgp, hgp' n, hc]

end IdealizationData

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {K : OrderedGluing}
  {φ : K.Space → CuspCompactification S.Γ}

/-- **The vertex map of an idealization.** If the lifts extend to the corners, then the points at
infinity of the corners are given by an equivariant map at the corners over hyperbolic space and are
the parabolic fixed points at the others. -/
theorem IdealizationData.exists_vertexMap (hΓ : S.IsOriented) (D : IdealizationData S.Γ K φ)
    {L : Fin K.numTet → C(stdSimplex ℝ (Fin 4), CuspidalHalfSpace S.Γ)}
    (hL : ∀ t x, (∀ i, x ≠ stdSimplex.vertex i) → L t x = CuspidalHalfSpace.ofPoint (D.lift t x))
    (hLp : ∀ t i p, L t (stdSimplex.vertex i) = CuspidalHalfSpace.ofCusp p → D.point t i = p.1) :
    ∃ ψ : K.Space → UpperHalfSpace → OnePoint ℂ,
      (∀ g : SL(2, ℂ), moebius g ∈ S.Γ → ∀ w x,
        ψ w (moebius g x) = moebiusAtInfinity g (ψ w x)) ∧
      ∀ t i, CuspidalHalfSpace.idealPoint (ψ (K.toSpace t (stdSimplex.vertex i)))
        (L t (stdSimplex.vertex i)) = D.point t i := by
  let _ := CompleteStructure.infinityAction hΓ
  have hfree (γ : S.Γ) (x : UpperHalfSpace) (hx : γ • x = x) : γ = 1 :=
    Subtype.ext (S.free γ.1 γ.2 x hx)
  have hact (g : SL(2, ℂ)) (hg : moebius g ∈ S.Γ) (p : OnePoint ℂ) :
      (⟨moebius g, hg⟩ : S.Γ) • p = moebiusAtInfinity g p :=
    SiteCells.moebiusAtInfinity_eq_of_moebius_eq (CompleteStructure.moebius_lift hΓ _) p
  choose ψ hψ hψv using fun w : K.Space => MulAction.exists_equivariant_eq
    (fun (γ : S.Γ) x hx (p : OnePoint ℂ) => hfree γ x hx ▸ one_smul S.Γ p)
    (ι := {a : (Fin K.numTet × Fin 4) × UpperHalfSpace //
      K.toSpace a.1.1 (stdSimplex.vertex a.1.2) = w ∧
        L a.1.1 (stdSimplex.vertex a.1.2) = CuspidalHalfSpace.ofPoint a.2})
    (x := fun a => a.1.2) (q := fun a => D.point a.1.1.1 a.1.1.2) fun a b γ hab => by
      obtain ⟨k, hk, hkL, hkp⟩ := D.exists_translate_vertex_eq hL (a.2.1.trans b.2.1.symm)
      rw [a.2.2, b.2.2, CuspidalHalfSpace.translate_ofPoint] at hkL
      have hγ := hfree ((⟨moebius k, hk⟩ : S.Γ)⁻¹ * γ) a.1.2 (by
        rw [mul_smul, hab, inv_smul_eq_iff]
        exact (Sum.inl_injective hkL).symm)
      rw [← inv_mul_eq_one.1 hγ, hact, hkp]
  refine ⟨ψ, fun g hg w x => (hψ w ⟨moebius g, hg⟩ x).trans (hact g hg _), fun t i => ?_⟩
  rcases hx : L t (stdSimplex.vertex i) with x | p
  · exact hψv _ ⟨((t, i), x), rfl, hx⟩
  · exact (hLp t i p hx).symm

/-- **An idealization from a vertex map.** Lifts of the closed tetrahedra that send only corners to
parabolic fixed points and an equivariant assignment of points at infinity to the lifted vertices,
with distinct values on each tetrahedron, give an idealization. -/
def IdealizationData.ofVertexMap (hΓ : S.IsOriented)
    (L : Fin K.numTet → C(stdSimplex ℝ (Fin 4), CuspidalHalfSpace S.Γ))
    (hL : ∀ t x, CuspCompactification.mk (L t x) = φ (K.toSpace t x))
    (hp : ∀ t x, (∀ i, x ≠ stdSimplex.vertex i) → L t x ∈ range CuspidalHalfSpace.ofPoint)
    (ψ : K.Space → UpperHalfSpace → OnePoint ℂ)
    (hψ : ∀ g : SL(2, ℂ), moebius g ∈ S.Γ → ∀ w x,
      ψ w (moebius g x) = moebiusAtInfinity g (ψ w x))
    (hd : ∀ t, Function.Injective fun i =>
      CuspidalHalfSpace.idealPoint (ψ (K.toSpace t (stdSimplex.vertex i)))
        (L t (stdSimplex.vertex i))) :
    IdealizationData S.Γ K φ where
  regime := ⟨hΓ, S.free, S.properlyDiscontinuous⟩
  lift t x := (L t x).toPoint
  continuousOn_lift t := by
    rw [CuspidalHalfSpace.isOpenEmbedding_ofPoint.isInducing.continuousOn_iff]
    exact (L t).continuous.continuousOn.congr fun x hx =>
      CuspidalHalfSpace.ofPoint_toPoint (hp t x hx)
  lift_spec t x hx := by rw [CuspidalHalfSpace.ofPoint_toPoint (hp t x hx), hL]
  point t i := CuspidalHalfSpace.idealPoint (ψ (K.toSpace t (stdSimplex.vertex i)))
    (L t (stdSimplex.vertex i))
  distinct := hd
  tendsto_lift t i := by
    have hlim : Tendsto (fun x => CuspidalHalfSpace.ofPoint (L t x).toPoint)
        (𝓝[≠] stdSimplex.vertex i) (𝓝 (L t (stdSimplex.vertex i))) :=
      (((L t).continuous.tendsto _).mono_left nhdsWithin_le_nhds).congr'
        ((stdSimplex.eventually_ne_vertex i).mono fun x hx =>
          (CuspidalHalfSpace.ofPoint_toPoint (hp t x hx)).symm)
    rcases h : L t (stdSimplex.vertex i) with x | p <;> rw [h] at hlim
    · exact Or.inr ⟨x, CuspidalHalfSpace.isOpenEmbedding_ofPoint.isInducing.tendsto_nhds_iff.2 hlim⟩
    · exact Or.inl (CuspidalHalfSpace.tendsto_idealNhds hlim)
  exists_glue f := by
    let F (f : Fin K.numTet × Fin 4) : C(stdSimplex ℝ (Fin 3), CuspidalHalfSpace S.Γ) :=
      (L f.1).comp ⟨stdSimplex.map f.2.succAbove, stdSimplex.continuous_map _⟩
    have hne {x : stdSimplex ℝ (Fin 3)} (hx : ∀ i, x ≠ stdSimplex.vertex i) (i : Fin 4) :=
      stdSimplex.map_ne_vertex (Fin.succAbove_right_injective (p := i)) hx
    obtain ⟨g, hg, h⟩ := S.exists_translate_eq_of_mk_eq_simplex hΓ (F f) (F (K.partner f))
      (fun x hx => hp _ _ (hne (stdSimplex.ne_vertex_of_ne_zero zero_ne_one (hx 0).ne' (hx 1).ne')
        f.2)) fun x => (hL _ _).trans <|
          (congrArg φ (K.toSpace_face_partner f x)).trans (hL _ _).symm
    refine ⟨g, hg, fun x hx => ?_, fun j => ?_⟩
    · refine (CuspidalHalfSpace.isOpenEmbedding_ofPoint (Γ := S.Γ)).injective ?_
      rw [← CuspidalHalfSpace.translate_ofPoint g hg, CuspidalHalfSpace.ofPoint_toPoint
        (hp _ _ (hne hx f.2)), CuspidalHalfSpace.ofPoint_toPoint (hp _ _ (hne hx _))]
      exact h x
    · have hj := h (stdSimplex.vertex j)
      have hK := K.toSpace_face_partner f (stdSimplex.vertex j)
      simp only [F, ContinuousMap.comp_apply, ContinuousMap.coe_mk, stdSimplex.map_vertex] at hj
      simp only [SingularSubdivision.face, ContinuousMap.coe_mk, stdSimplex.map_vertex] at hK
      rw [← hj, ← hK, CuspidalHalfSpace.idealPoint_translate hg (hψ g hg _)]

end Hyperbolic

end

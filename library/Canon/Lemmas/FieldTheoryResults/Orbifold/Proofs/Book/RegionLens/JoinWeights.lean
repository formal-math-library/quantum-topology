/-
The weights of a joined system.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.JoinGlue
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.GluedWeights

/-!
# The weights of a joined system

The exponents at the edges of a cut system and of the bands in the cuts add up at each middle of
an edge.  Below height one a middle belongs to one band alone.  When no two vertices upstairs lie
over one vertex downstairs, the joined system has the vertices of the glued one and those of the
bands below height one.

## Main definitions

* `FieldTheoryResults.Orbifold.mappedShare`: exponents added at a point of another space.
* `FieldTheoryResults.Orbifold.joinExponents`: the exponents of a joined system from those of its parts.

## Main results

* `FieldTheoryResults.Orbifold.isCentreWeighting_joinSystem`: the weighting.
* `FieldTheoryResults.Orbifold.systemFactor_joinSystem`: the weights of the vertices.
-/

open Set Function CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.TetraSystem
open scoped Manifold
open Relation (EqvGen)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {X M W : Type} [TopologicalSpace X] [TopologicalSpace M] [TopologicalSpace W] {B : Set M}
  {ι : Type} [Fintype ι] {S : ι → BordismB.ClosedOrientedManifold 2} {c : C(X, M)}
  {T : TetraSystem M B} {ℓ : Fin T.card → C(stdSimplex ℝ (Fin 4), X)}
  {P : ∀ i, SurfacePattern (S i)}
  {C : ∀ i, TetraSystem (BordismB.cylinder (S i)).carrier
    ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder (S i)).carrier)}
  {face : ∀ i, Fin (P i).card → Fin (C i).card × Fin 4}
  {f : C(X, W)} {β : ∀ i, C((BordismB.cylinder (S i)).carrier, W)}
  {att : {a // cutMate T ℓ a = none} ≃ Σ i, Fin (P i).card}

open scoped Classical in
/-- The exponents of tetrahedra in one space, added at a point of another along a map. -/
def mappedShare {Y : Type} {n : ℕ} (g : Y → W) (cell : Fin n → stdSimplex ℝ (Fin 4) → Y)
    (u : Fin n → Fin 4 → Fin 4 → ℕ) (x : W) : ℕ :=
  ∑ t, ∑ p : Fin 4 × Fin 4,
    if p.1 < p.2 ∧ g (cell t (edgeMiddle p.1 p.2)) = x then u t p.1 p.2 else 0

variable (T C) in
/-- The exponents of the joined system from those upstairs and those of the bands. -/
def joinExponents (u : Fin T.card → Fin 4 → Fin 4 → ℕ)
    (v : ∀ i, Fin (C i).card → Fin 4 → Fin 4 → ℕ) :
    Fin (T.card + Fintype.card (Σ i, Fin (C i).card)) → Fin 4 → Fin 4 → ℕ :=
  fun t => Sum.elim u (fun b => v b.1 b.2) ((joinIndex T C).symm t)

/-- A point of a face that is a vertex comes from a vertex of the triangle. -/
theorem exists_vertex_of_face {j a : Fin 4} {q : stdSimplex ℝ (Fin 3)}
    (h : stdSimplex.map j.succAbove q = stdSimplex.vertex a) :
    ∃ l, q = stdSimplex.vertex l := by
  have ha : a ≠ j := by
    rintro rfl
    have := DFunLike.congr_fun h a
    rw [coord_face_self] at this
    simp [stdSimplex.vertex] at this
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq ha
  refine ⟨l, stdSimplex.ext (funext fun m => ?_)⟩
  have := DFunLike.congr_fun h (j.succAbove m)
  rw [coord_face] at this
  refine this.trans ?_
  simp [stdSimplex.vertex, Pi.single_apply]

/-- Steps carry vertices to vertices. -/
theorem exists_vertex_of_glue {Y : Type} [TopologicalSpace Y] {B' : Set Y}
    {S : TetraSystem Y B'} {z z' : Fin S.card × stdSimplex ℝ (Fin 4)}
    (h : EqvGen S.Glue z z') :
    (∃ a, z.2 = stdSimplex.vertex a) ↔ ∃ a, z'.2 = stdSimplex.vertex a := by
  induction h with
  | rel z z' h =>
    obtain ⟨j, j', q, -, hz, hz'⟩ := h
    have key : ∀ i i' : Fin 4, (∃ a, stdSimplex.map i.succAbove q = stdSimplex.vertex a) →
        ∃ a, stdSimplex.map i'.succAbove q = stdSimplex.vertex a := fun i i' ⟨a, ha⟩ => by
      obtain ⟨l, rfl⟩ := exists_vertex_of_face ha
      exact ⟨i'.succAbove l, stdSimplex.map_vertex ..⟩
    rw [hz, hz']
    exact ⟨key j j', key j' j⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

variable (hJ : IsAttached c T ℓ P C face f β att)
include hJ

omit [Fintype ι] in
/-- A point of height one of a band lies in the space upstairs. -/
theorem exists_of_height_eq_one {i : ι} {z : (BordismB.cylinder (S i)).carrier}
    (h : cylinderHeight (S i) z = 1) :
    ∃ (a : {a // cutMate T ℓ a = none}) (q : stdSimplex ℝ (Fin 3)),
      (att a).1 = i ∧ β i z = f (ℓ a.1.1 (stdSimplex.map a.1.2.succAbove q)) ∧
      ∃ x : Fin (P i).card,
        (C i).cell (face i x).1 (stdSimplex.map (face i x).2.succAbove q) = z := by
  obtain ⟨x, q, hq⟩ := (P i).surjective (BordismB.cylinderDiffeomorph (S i) z).2
  have hz : z = cylinderLevel (S i) (⟨1, right_mem_Icc.2 zero_le_one⟩, (P i).tri x q) := by
    refine (BordismB.cylinderDiffeomorph (S i)).injective ?_
    change BordismB.cylinderDiffeomorph (S i) z = BordismB.cylinderDiffeomorph (S i) _
    rw [SurfacePattern.cylinderDiffeomorph_level]
    exact Prod.ext (Subtype.ext h) hq.symm
  have ha := hJ.attach_eq (att.symm ⟨i, x⟩) q
  rw [show att (att.symm ⟨i, x⟩) = ⟨i, x⟩ from att.apply_symm_apply _] at ha
  exact ⟨att.symm ⟨i, x⟩, q, by rw [Equiv.apply_symm_apply],
    (congrArg (β i) hz).trans ha.symm, x, ((hJ.isTop i).cell_apply x q).trans hz.symm⟩

omit [Fintype ι] in
/-- Below height one a point belongs to one band alone. -/
theorem band_eq_of_height_ne_one {i k : ι} {z : (BordismB.cylinder (S i)).carrier}
    {z' : (BordismB.cylinder (S k)).carrier} (hz : cylinderHeight (S i) z ≠ 1)
    (e : β i z = β k z') : i = k := by
  by_contra hik
  obtain ⟨x, hx⟩ := hJ.mem_range_of_eq i k z z' hik e
  exact hz (hJ.height_eq_one i z x hx.symm)

omit [Fintype ι] in
/-- Below height one, the lower end is what lies in the free part. -/
theorem pointWeight_band {i : ι} {z : (BordismB.cylinder (S i)).carrier}
    (hz : cylinderHeight (S i) z ≠ 1) :
    pointWeight (⋃ k, β k '' {w | cylinderHeight (S k) w = 0}) (β i z) =
      pointWeight ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder (S i)).carrier) z := by
  obtain ⟨⟨s, x⟩, rfl⟩ := bijective_cylinderLevel.surjective z
  have hs : ∀ s' x', cylinderHeight (S i) (cylinderLevel (S i) (s', x')) = s' := fun s' x' => by
    rw [cylinderHeight, SurfacePattern.cylinderDiffeomorph_level]
  rw [hs] at hz
  classical
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · obtain ⟨k, w, hw, e⟩ := mem_iUnion.1 h
    obtain rfl := band_eq_of_height_ne_one hJ (by rwa [hs]) e.symm
    obtain rfl := hJ.band_injective i e
    exact (cylinderLevel_mem_boundary_iff _ _).2 (.inl ((hs s x).symm.trans hw))
  · exact mem_iUnion.2 ⟨i, _, (hs s x).trans
      (((cylinderLevel_mem_boundary_iff s x).1 h).resolve_right hz), rfl⟩

omit [Fintype ι] in
/-- The space upstairs is off the free part. -/
theorem pointWeight_upstairs (x : X) :
    pointWeight (⋃ k, β k '' {w | cylinderHeight (S k) w = 0}) (f x) = 2 :=
  if_neg fun h => by
    obtain ⟨k, z, hz, e⟩ := mem_iUnion.1 h
    exact zero_ne_one (hz.symm.trans (hJ.height_eq_one k z x e))

/-- The shares in the joined system are those of its parts, added. -/
theorem centreShare_joinSystem (u : Fin T.card → Fin 4 → Fin 4 → ℕ)
    (v : ∀ i, Fin (C i).card → Fin 4 → Fin 4 → ℕ) (x : W) :
    centreShare (joinSystem hJ) (joinExponents T C u v) x =
      mappedShare f (fun t => ℓ t) u x +
        ∑ i, mappedShare (β i) (fun t => (C i).cell t) (v i) x := by
  classical
  show ∑ t : Fin (T.card + Fintype.card (Σ i, Fin (C i).card)),
    centreShareAt (joinSystem hJ) (joinExponents T C u v t) t x = _
  rw [← (joinIndex T C).sum_comp, Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [centreShareAt, mappedShare, TetraSystem.edgeCentre, joinSystem, systemOfGluing,
    joinExponents, joinCell, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
    ContinuousMap.comp_apply]

/-- **The weighting of the joined system.**  Weightings of the bands below height one, and
exponents upstairs that with those of the bands add up to two at the middles upstairs. -/
theorem isCentreWeighting_joinSystem (u : Fin T.card → Fin 4 → Fin 4 → ℕ)
    (v : ∀ i, Fin (C i).card → Fin 4 → Fin 4 → ℕ)
    (hv : ∀ i, ∀ z ∈ (C i).edgeCentres, cylinderHeight (S i) z ≠ 1 →
      centreShare (C i) (v i) z =
        pointWeight ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder (S i)).carrier) z)
    (hu : ∀ x, f x ∈ (joinSystem hJ).edgeCentres →
      mappedShare f (fun t => ℓ t) u (f x) +
        ∑ i, mappedShare (β i) (fun t => (C i).cell t) (v i) (f x) = 2) :
    IsCentreWeighting (joinSystem hJ) (joinExponents T C u v) := by
  classical
  intro w hw
  rw [centreShare_joinSystem hJ]
  by_cases hr : w ∈ range f
  · obtain ⟨x, rfl⟩ := hr
    rw [hu x hw, pointWeight_upstairs hJ]
  obtain ⟨t, a, b, hab, rfl⟩ := (joinSystem hJ).mem_edgeCentres.1 hw
  obtain ⟨t | ⟨i, t⟩, rfl⟩ := (joinIndex T C).surjective t
  · refine absurd ⟨ℓ t (edgeMiddle a b), ?_⟩ hr
    simp [TetraSystem.edgeCentre, joinSystem, systemOfGluing, joinCell]
  have e : (joinSystem hJ).edgeCentre (joinIndex T C (.inr ⟨i, t⟩)) a b =
      β i ((C i).edgeCentre t a b) := by
    simp [TetraSystem.edgeCentre, joinSystem, systemOfGluing, joinCell]
  rw [e] at hr ⊢
  have hz : cylinderHeight (S i) ((C i).edgeCentre t a b) ≠ 1 := fun h1 =>
    let ⟨_, _, _, h, _⟩ := exists_of_height_eq_one hJ h1
    hr ⟨_, h.symm⟩
  rw [pointWeight_band hJ hz, ← hv i _ ((C i).mem_edgeCentres.2 ⟨t, a, b, hab, rfl⟩) hz]
  have h₀ : mappedShare f (fun t => ℓ t) u (β i ((C i).edgeCentre t a b)) = 0 :=
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      if_neg fun h => hr ⟨_, h.2⟩
  have h₁ : ∀ k, k ≠ i → mappedShare (β k) (fun t => (C k).cell t) (v k)
      (β i ((C i).edgeCentre t a b)) = 0 := fun k hk =>
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      if_neg fun h => hk (band_eq_of_height_ne_one hJ hz h.2.symm).symm
  rw [h₀, zero_add, Fintype.sum_eq_single i h₁]
  simp only [mappedShare, centreShare, centreShareAt, (hJ.band_injective i).eq_iff,
    TetraSystem.edgeCentre]
  congr!

variable {k : Type w} [Field k] {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞]
  [BraidedCategory 𝒞] [RightRigidCategory 𝒞] [Preadditive 𝒞] [Linear k 𝒞]
  [MonoidalPreadditive 𝒞] [MonoidalLinear k 𝒞] {θ : 𝟭 𝒞 ≅ 𝟭 𝒞} (D : SpecialOrbifoldDatum k θ)

open scoped Classical in
/-- **The weights of the vertices of the joined system**: those of the glued system, times those
of the vertices of the bands below height one, when the vertices upstairs are not doubled. -/
theorem systemFactor_joinSystem (hB : ∀ t a, T.cell t (stdSimplex.vertex a) ∉ B)
    (hinj : ∀ t a t' a', T.cell t (stdSimplex.vertex a) = T.cell t' (stdSimplex.vertex a') →
      ℓ t (stdSimplex.vertex a) = ℓ t' (stdSimplex.vertex a')) :
    systemFactor D (joinSystem hJ) = systemFactor D T *
      ∏ i, ((D.phi ^ ∑ z ∈ (vertexPoints (C i)).filter fun z => cylinderHeight (S i) z ≠ 1,
        pointWeight ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder (S i)).carrier) z : kˣ) : k) := by
  let U : Finset X := Finset.univ.image fun a : Fin T.card × Fin 4 => ℓ a.1 (stdSimplex.vertex a.2)
  let L : ∀ i, Finset W := fun i =>
    ((vertexPoints (C i)).filter fun z => cylinderHeight (S i) z ≠ 1).image (β i)
  have hmemU : ∀ x, x ∈ U ↔ ∃ t a, ℓ t (stdSimplex.vertex a) = x := fun x => by
    simp [U, Prod.exists]
  have hset : vertexPoints (joinSystem hJ) = U.image f ∪ Finset.univ.biUnion L := by
    ext w
    simp only [mem_vertexPoints, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
      Finset.mem_univ, true_and, L, Finset.mem_filter, hmemU]
    constructor
    · rintro ⟨t, a, rfl⟩
      obtain ⟨t | ⟨i, t⟩, rfl⟩ := (joinIndex T C).surjective t
      · exact .inl ⟨_, ⟨t, a, rfl⟩, by simp [joinSystem, systemOfGluing, joinCell]⟩
      have e : (joinSystem hJ).cell (joinIndex T C (.inr ⟨i, t⟩)) (stdSimplex.vertex a) =
          β i ((C i).cell t (stdSimplex.vertex a)) := by
        simp [joinSystem, systemOfGluing, joinCell]
      by_cases hz : cylinderHeight (S i) ((C i).cell t (stdSimplex.vertex a)) = 1
      · obtain ⟨b, q, -, hf, x, hx⟩ := exists_of_height_eq_one hJ hz
        obtain ⟨a', ha'⟩ := (exists_vertex_of_glue ((hJ.isTop i).isGlued
          ((face i x).1, stdSimplex.map (face i x).2.succAbove q)
          (t, stdSimplex.vertex a) hx)).2 ⟨a, rfl⟩
        obtain ⟨l, hl⟩ := exists_vertex_of_face ha'
        subst hl
        rw [stdSimplex.map_vertex] at hf
        exact .inl ⟨_, ⟨b.1.1, _, rfl⟩, hf.symm.trans e.symm⟩
      exact .inr ⟨i, _, ⟨⟨t, a, rfl⟩, hz⟩, e.symm⟩
    · rintro (⟨x, ⟨t, a, rfl⟩, rfl⟩ | ⟨i, z, ⟨⟨t, a, rfl⟩, -⟩, rfl⟩)
      · exact ⟨joinIndex T C (.inl t), a, by simp [joinSystem, systemOfGluing, joinCell]⟩
      · exact ⟨joinIndex T C (.inr ⟨i, t⟩), a, by simp [joinSystem, systemOfGluing, joinCell]⟩
  have hL : ∀ i, ∀ w ∈ L i, ∃ z, cylinderHeight (S i) z ≠ 1 ∧ β i z = w := fun i w hw => by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
    exact ⟨z, (Finset.mem_filter.1 hz).2, rfl⟩
  have hd : Disjoint (U.image f) (Finset.univ.biUnion L) := by
    refine Finset.disjoint_left.2 fun w hw hw' => ?_
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hw'
    obtain ⟨z, hz, e⟩ := hL i _ hi
    exact hz (hJ.height_eq_one i z x e)
  have hLd : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint L := fun i _ l _ hil =>
    Finset.disjoint_left.2 fun w hi hl => by
      obtain ⟨z, hz, rfl⟩ := hL i w hi
      obtain ⟨z', -, e⟩ := hL l _ hl
      exact hil (band_eq_of_height_ne_one hJ hz e.symm)
  have hUT : U.image c = vertexPoints T := by
    ext y
    simp only [Finset.mem_image, hmemU, mem_vertexPoints]
    constructor
    · rintro ⟨x, ⟨t, a, rfl⟩, rfl⟩
      exact ⟨t, a, (hJ.collapse t _).symm⟩
    · rintro ⟨t, a, rfl⟩
      exact ⟨_, ⟨t, a, rfl⟩, hJ.collapse t _⟩
  have hcU : Set.InjOn c U := fun x hx x' hx' e => by
    obtain ⟨t, a, rfl⟩ := (hmemU x).1 hx
    obtain ⟨t', a', rfl⟩ := (hmemU x').1 hx'
    rw [hJ.collapse, hJ.collapse] at e
    exact hinj _ _ _ _ e
  have hTsum : ∑ y ∈ vertexPoints T, pointWeight B y = ∑ _x ∈ U, 2 := by
    rw [← hUT, Finset.sum_image hcU]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨t, a, rfl⟩ := (hmemU x).1 hx
    rw [hJ.collapse]
    exact if_neg (hB t a)
  simp only [systemFactor]
  rw [hset, Finset.sum_union hd, Finset.sum_biUnion hLd,
    Finset.sum_image fun x _ y _ h => hJ.injective h, hTsum, pow_add, Units.val_mul,
    ← Finset.prod_pow_eq_pow_sum Finset.univ (fun i => ∑ x ∈ L i, _), Units.coe_prod]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun i _ => ?_)
  · exact congrArg (fun m : ℕ => ((D.phi ^ m : kˣ) : k))
      (Finset.sum_congr rfl fun x _ => pointWeight_upstairs hJ x)
  · refine congrArg (fun m : ℕ => ((D.phi ^ m : kˣ) : k)) ?_
    rw [Finset.sum_image fun x _ y _ h => hJ.band_injective i h]
    exact Finset.sum_congr rfl fun z hz => pointWeight_band hJ (Finset.mem_filter.1 hz).2

end FieldTheoryResults.Orbifold

end

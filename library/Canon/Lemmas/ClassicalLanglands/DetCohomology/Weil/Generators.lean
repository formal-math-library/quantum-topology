import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.GlobalRatio
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Twist

/-!
# Global sections generating along the two fibres of the coordinate

Two finite families of global sections of a line bundle are given, each generating along one of the
fibres of the coordinate and vanishing along the other. A tuple of scalars in an algebra gives the
map from the trivial line bundle of the combination, compatibly with changes of base; where the
combination of the first family generates along the zeros, this map is bijective there.

## Main definitions

* `DetCohomology.Weil.Twisted.Generators`, `DetCohomology.Weil.Twisted.Generators.map`,
  `DetCohomology.Weil.Twisted.Generators.baseChange`.

## Main statements

* `DetCohomology.Weil.Twisted.Generators.comm_map`,
  `DetCohomology.Weil.Twisted.Generators.good₀_map`,
  `DetCohomology.Weil.Twisted.Generators.good₁_map`.
-/

universe u

namespace DetCohomology.Weil

variable {R P : Type u} [CommRing R] [CommRing P] [Algebra R P] {r : ℕ} {Q : Charts R P}
  {E : Bundle Q r} {L M : Twisted E}

/-- Finite families of global sections, the first spanning the line bundle over the base along the
zeros of the coordinate and vanishing along the poles, the second the other way round. -/
structure Twisted.Generators (M : Twisted E) where
  /-- The number of sections generating along the zeros. -/
  n₀ : ℕ
  /-- The number of sections generating along the poles. -/
  n₁ : ℕ
  /-- The sections generating along the zeros. -/
  v : Fin n₀ → M.T.Y.carrier
  /-- The sections generating along the poles. -/
  w : Fin n₁ → M.T.Y.carrier
  v_mem₀ : ∀ i, v i ∈ M.Y₀
  w_mem₁ : ∀ j, w j ∈ M.Y₁
  v_vanish : ∀ i, ∃ z ∈ M.Y₁, v i = ((Q.t⁻¹ : Pˣ) : P) • z
  w_vanish : ∀ j, ∃ z ∈ M.Y₀, w j = (Q.t : P) • z
  gen₀ : ∀ y ∈ M.Y₀, ∃ c : Fin n₀ → R, ∃ z ∈ M.Y₀, y = (∑ i, c i • v i) + (Q.t : P) • z
  gen₁ : ∀ y ∈ M.Y₁, ∃ c : Fin n₁ → R, ∃ z ∈ M.Y₁,
    y = (∑ j, c j • w j) + ((Q.t⁻¹ : Pˣ) : P) • z

namespace Twisted.Generators

variable (G : M.Generators)

theorem v_mem₁ (i : Fin G.n₀) : G.v i ∈ M.Y₁ := by
  obtain ⟨z, hz, h⟩ := G.v_vanish i
  rw [h]
  exact Cover.smul_mem_of_mem Q.infty.coe_mem hz

theorem w_mem₀ (j : Fin G.n₁) : G.w j ∈ M.Y₀ := by
  obtain ⟨z, hz, h⟩ := G.w_vanish j
  rw [h]
  exact Cover.smul_mem_of_mem Q.zero.coe_mem hz

variable {S : Type u} [CommRing S] [Algebra R S] {P' : Type u} [CommRing P'] [Algebra S P']
  [Algebra R P'] [IsScalarTower R S P'] {Q' : Charts S P'} {h : Q.Hom S Q'} {E' : Bundle Q' r}
  {g : Bundle.Hom h E E'} {L' M' : Twisted E'} (m : Twisted.Hom g M M')

/-- The combination of the images of the sections with given scalars. -/
noncomputable def comb (x : Fin G.n₀ ⊕ Fin G.n₁ → S) : M'.T.Y.carrier :=
  (∑ i, x (Sum.inl i) • m.mapY.toLin (G.v i)) + ∑ j, x (Sum.inr j) • m.mapY.toLin (G.w j)

theorem comb_mem₀ (x : Fin G.n₀ ⊕ Fin G.n₁ → S) : G.comb m x ∈ M'.Y₀ :=
  (M'.Y₀.restrictScalars S).add_mem
    ((M'.Y₀.restrictScalars S).sum_mem fun i _ ↦
      (M'.Y₀.restrictScalars S).smul_mem _ (m.zero.mapsTo _ (G.v_mem₀ i)))
    ((M'.Y₀.restrictScalars S).sum_mem fun j _ ↦
      (M'.Y₀.restrictScalars S).smul_mem _ (m.zero.mapsTo _ (G.w_mem₀ j)))

theorem comb_mem₁ (x : Fin G.n₀ ⊕ Fin G.n₁ → S) : G.comb m x ∈ M'.Y₁ :=
  (M'.Y₁.restrictScalars S).add_mem
    ((M'.Y₁.restrictScalars S).sum_mem fun i _ ↦
      (M'.Y₁.restrictScalars S).smul_mem _ (m.infty.mapsTo _ (G.v_mem₁ i)))
    ((M'.Y₁.restrictScalars S).sum_mem fun j _ ↦
      (M'.Y₁.restrictScalars S).smul_mem _ (m.infty.mapsTo _ (G.w_mem₁ j)))

/-- The map of the combination from the trivial line bundle. -/
noncomputable def map (L' : Twisted E') (x : Fin G.n₀ ⊕ Fin G.n₁ → S) : Map L'.trivial M' :=
  L'.sectionMap (G.comb m x) (G.comb_mem₀ m x) (G.comb_mem₁ m x)

/-- The map of a combination goes to that of the images of the scalars. -/
theorem comm_map (L' : Twisted E') {T : Type u} [CommRing T] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] {P'' : Type u} [CommRing P''] [Algebra T P''] [Algebra S P'']
    [Algebra R P''] [IsScalarTower R T P''] [IsScalarTower S T P''] [IsScalarTower R S P'']
    {Q'' : Charts T P''} {h'' : Q.Hom T Q''} {E'' : Bundle Q'' r} {g'' : Bundle.Hom h'' E E''}
    (L'' : Twisted E'') {M'' : Twisted E''} (m'' : Twisted.Hom g'' M M'')
    (x : Fin G.n₀ ⊕ Fin G.n₁ → S) :
    Map.Comm (Twisted.Hom.trivial (g := g.factor g'') (L := L') (L' := L'')) (m.factor m'')
      (G.map m L' x) (G.map m'' L'' fun s ↦ algebraMap S T (x s)) := by
  have e : (m.factor m'').mapY.toLin (G.comb m x) =
      G.comb m'' fun s ↦ algebraMap S T (x s) := by
    simp only [comb, map_add, map_sum, map_smul, algebraMap_smul]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_ <;>
      exact BaseMap.factor_apply h.isBaseChange m.mapY m''.mapY _
  have hc := Twisted.Hom.comm_sectionMap L' L'' (m.factor m'') (G.comb_mem₀ m x) (G.comb_mem₁ m x)
  unfold map
  simpa only [e] using hc

/-- The map of a combination is bijective along the zeros when the first family's combination
generates there. -/
theorem good₀_map (L' : Twisted E') (x : Fin G.n₀ ⊕ Fin G.n₁ → S)
    (hgen : ∀ y ∈ M'.Y₀, ∃ p : Q'.zero.ring, ∃ z ∈ M'.Y₀,
      y = (p : P') • (∑ i, x (Sum.inl i) • m.mapY.toLin (G.v i)) + (Q'.t : P') • z) :
    (G.map m L' x).Good₀ := by
  refine L'.good₀_sectionMap _ _ fun y hy ↦ ?_
  obtain ⟨p, z, hz, rfl⟩ := hgen y hy
  choose u hu e using G.w_vanish
  refine ⟨p, z - (p : P') • ∑ j, x (Sum.inr j) • m.mapY.toLin (u j), sub_mem hz
    (Cover.smul_mem_of_mem p.2 ((M'.Y₀.restrictScalars S).sum_mem fun j _ ↦
      (M'.Y₀.restrictScalars S).smul_mem _ (m.zero.mapsTo _ (hu j)))), ?_⟩
  have h' : ∑ j, x (Sum.inr j) • m.mapY.toLin (G.w j) =
      (Q'.t : P') • ∑ j, x (Sum.inr j) • m.mapY.toLin (u j) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [e, m.mapY.map_smul, h.map_t, smul_comm]
  rw [comb, h', smul_add, smul_sub, smul_comm (Q'.t : P') (p : P')]
  abel

/-- The map of a combination is bijective along the poles when the second family's combination
generates there. -/
theorem good₁_map (L' : Twisted E') (x : Fin G.n₀ ⊕ Fin G.n₁ → S)
    (hgen : ∀ y ∈ M'.Y₁, ∃ p : Q'.infty.ring, ∃ z ∈ M'.Y₁,
      y = (p : P') • (∑ j, x (Sum.inr j) • m.mapY.toLin (G.w j)) +
        ((Q'.t⁻¹ : P'ˣ) : P') • z) :
    (G.map m L' x).Good₁ := by
  refine L'.good₁_sectionMap _ _ fun y hy ↦ ?_
  obtain ⟨p, z, hz, rfl⟩ := hgen y hy
  choose u hu e using G.v_vanish
  refine ⟨p, z - (p : P') • ∑ i, x (Sum.inl i) • m.mapY.toLin (u i), sub_mem hz
    (Cover.smul_mem_of_mem p.2 ((M'.Y₁.restrictScalars S).sum_mem fun i _ ↦
      (M'.Y₁.restrictScalars S).smul_mem _ (m.infty.mapsTo _ (hu i)))), ?_⟩
  have h' : ∑ i, x (Sum.inl i) • m.mapY.toLin (G.v i) =
      ((Q'.t⁻¹ : P'ˣ) : P') • ∑ i, x (Sum.inl i) • m.mapY.toLin (u i) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [e, m.mapY.map_smul, h.map_t_inv, smul_comm]
  rw [comb, h', smul_add, smul_sub, smul_comm ((Q'.t⁻¹ : P'ˣ) : P') (p : P')]
  abel

/-- The images of the families after a change of base. -/
def baseChange : M'.Generators where
  n₀ := G.n₀
  n₁ := G.n₁
  v i := m.mapY.toLin (G.v i)
  w j := m.mapY.toLin (G.w j)
  v_mem₀ i := m.zero.mapsTo _ (G.v_mem₀ i)
  w_mem₁ j := m.infty.mapsTo _ (G.w_mem₁ j)
  v_vanish i := by
    obtain ⟨z, hz, e⟩ := G.v_vanish i
    exact ⟨_, m.infty.mapsTo z hz, by rw [e, m.mapY.map_smul, h.map_t_inv]⟩
  w_vanish j := by
    obtain ⟨z, hz, e⟩ := G.w_vanish j
    exact ⟨_, m.zero.mapsTo z hz, by rw [e, m.mapY.map_smul, h.map_t]⟩
  gen₀ y hy := by
    have hy' := m.zero.mem_span y hy
    clear hy
    induction hy' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨y, hy, rfl⟩ := hy
      obtain ⟨c, z, hz, rfl⟩ := G.gen₀ y hy
      refine ⟨fun i ↦ algebraMap R S (c i), _, m.zero.mapsTo z hz, ?_⟩
      simp only [map_add, map_sum, map_smul, algebraMap_smul, m.mapY.map_smul, h.map_t]
    | zero => exact ⟨0, 0, zero_mem _, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨c, z, hz, rfl⟩ := ha
      obtain ⟨c', z', hz', rfl⟩ := hb
      refine ⟨c + c', z + z', add_mem hz hz', ?_⟩
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, smul_add]
      abel
    | smul s a _ ha =>
      obtain ⟨c, z, hz, rfl⟩ := ha
      refine ⟨fun i ↦ s * c i, s • z, (M'.Y₀.restrictScalars S).smul_mem s hz, ?_⟩
      simp only [smul_add, Finset.smul_sum, mul_smul]
      rw [smul_comm (Q'.t : P') s z]
  gen₁ y hy := by
    have hy' := m.infty.mem_span y hy
    clear hy
    induction hy' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨y, hy, rfl⟩ := hy
      obtain ⟨c, z, hz, rfl⟩ := G.gen₁ y hy
      refine ⟨fun i ↦ algebraMap R S (c i), _, m.infty.mapsTo z hz, ?_⟩
      simp only [map_add, map_sum, map_smul, algebraMap_smul, m.mapY.map_smul, h.map_t_inv]
    | zero => exact ⟨0, 0, zero_mem _, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨c, z, hz, rfl⟩ := ha
      obtain ⟨c', z', hz', rfl⟩ := hb
      refine ⟨c + c', z + z', add_mem hz hz', ?_⟩
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, smul_add]
      abel
    | smul s a _ ha =>
      obtain ⟨c, z, hz, rfl⟩ := ha
      refine ⟨fun i ↦ s * c i, s • z, (M'.Y₁.restrictScalars S).smul_mem s hz, ?_⟩
      simp only [smul_add, Finset.smul_sum, mul_smul]
      rw [smul_comm ((Q'.t⁻¹ : P'ˣ) : P') s z]

end Twisted.Generators

end DetCohomology.Weil

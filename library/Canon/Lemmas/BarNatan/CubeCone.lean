import Canon.Lemmas.BarNatan.CubeMatrix
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

/-!
# The formal complex of a cube as a cone

A cube with `n + 1` coordinates consists of its two faces on which the last coordinate is
constant, which are cubes with `n` coordinates, and of the edges that change the last
coordinate, which form a morphism of cubes from the face where it is `0` to the face where it
is `1`.  This file shows that the formal complex of a commutative cube, for an order of the
coordinates in which the last coordinate comes first, is isomorphic to the mapping cone,
shifted by `-1`, of the chain map between the formal complexes of the two faces
(`BarNatan.cubeComplexConeIso`), naturally in the cube
(`BarNatan.cubeComplexConeIso_hom_naturality`).  The isomorphism is the identity on the summands
of the first face and minus the identity on the summands of the second face.

This is the form of Bar-Natan's Lemma 4.4 (the bracket of a tangle with a distinguished
crossing is the cone of the saddle morphism between the brackets of its two smoothings) for
general commutative cubes.

## Recognising a shifted mapping cone

Let `φ : K ⟶ L` be a morphism of cochain complexes.  The complex `(mappingCone φ)⟦-1⟧` has the
chain objects `K.X j ⊞ L.X (j - 1)` and the differential `(d_K, 0; -φ, -d_L)`.  The file starts
by showing that a complex `M` whose chain objects are split in this way, compatibly with the
differentials, is isomorphic to `(mappingCone φ)⟦-1⟧` (`CochainComplex.mappingCone.splitIso`),
and that the isomorphism is natural (`CochainComplex.mappingCone.splitIso_hom_naturality`).
-/

open CategoryTheory

namespace CochainComplex.mappingCone

variable {C : Type*} [Category C] [Preadditive C] [Limits.HasBinaryBiproducts C]

/-- A *splitting* of a cochain complex `M` along a morphism `φ : K ⟶ L`: projections `p₀`, `p₁`
and inclusions `i₀`, `i₁` exhibiting every `M.X j` as the direct sum of `K.X j` and `L.X a`
with `a + 1 = j`, such that the differential of `M` is `d_K` on the first summands, minus
`d_L` on the second summands, and `φ` from the first summands to the second. -/
structure Splitting {K L : CochainComplex C ℤ} (φ : K ⟶ L) (M : CochainComplex C ℤ) where
  /-- The projections onto the first summands. -/
  p₀ : ∀ j, M.X j ⟶ K.X j
  /-- The inclusions of the first summands. -/
  i₀ : ∀ j, K.X j ⟶ M.X j
  /-- The projections onto the second summands. -/
  p₁ : ∀ j a, M.X j ⟶ L.X a
  /-- The inclusions of the second summands. -/
  i₁ : ∀ a j, L.X a ⟶ M.X j
  /-- The first inclusion is a section of the first projection. -/
  i₀_p₀ : ∀ j, i₀ j ≫ p₀ j = 𝟙 _
  /-- The second inclusion is a section of the second projection. -/
  i₁_p₁ : ∀ a j, a + 1 = j → i₁ a j ≫ p₁ j a = 𝟙 _
  /-- The first summand projects to zero in the second summand. -/
  i₀_p₁ : ∀ a j, a + 1 = j → i₀ j ≫ p₁ j a = 0
  /-- The second summand projects to zero in the first summand. -/
  i₁_p₀ : ∀ a j, a + 1 = j → i₁ a j ≫ p₀ j = 0
  /-- The two summands make up the whole chain object. -/
  p_i : ∀ a j, a + 1 = j → p₀ j ≫ i₀ j + p₁ j a ≫ i₁ a j = 𝟙 _
  /-- The first projection commutes with the differentials. -/
  p₀_d : ∀ j, p₀ j ≫ K.d j (j + 1) = M.d j (j + 1) ≫ p₀ (j + 1)
  /-- The differential followed by the second projection is `φ` on the first summand and minus
  the differential of `L` on the second summand. -/
  d_p₁ : ∀ a, M.d (a + 1) (a + 1 + 1) ≫ p₁ (a + 1 + 1) (a + 1) =
    p₀ (a + 1) ≫ φ.f (a + 1) - p₁ (a + 1) a ≫ L.d a (a + 1)

variable {K L : CochainComplex C ℤ} {φ : K ⟶ L} {M : CochainComplex C ℤ}

/-- The component of the comparison from a split complex to the mapping cone. -/
noncomputable def Splitting.hom (S : Splitting φ M) (j a : ℤ) (h : j + (-1) = a) :
    M.X j ⟶ (mappingCone φ).X a :=
  S.p₀ j ≫ (inl φ).v j a h - S.p₁ j a ≫ (inr φ).f a

/-- The component of the comparison from the mapping cone to a split complex. -/
noncomputable def Splitting.inv (S : Splitting φ M) (j a : ℤ) (h : a + 1 = j) :
    (mappingCone φ).X a ⟶ M.X j :=
  (fst φ).1.v a j h ≫ S.i₀ j - (snd φ).v a a (add_zero a) ≫ S.i₁ a j

/-- The two comparisons between a split complex and the mapping cone compose to the identity of
the split complex. -/
theorem Splitting.hom_inv (S : Splitting φ M) (j a : ℤ) (h : j + (-1) = a) (h' : a + 1 = j) :
    S.hom j a h ≫ S.inv j a h' = 𝟙 _ := by
  rw [Splitting.hom, Splitting.inv]
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc,
    inl_v_fst_v_assoc, inl_v_snd_v_assoc, inr_f_fst_v_assoc, inr_f_snd_v_assoc,
    Limits.zero_comp, Limits.comp_zero, sub_zero, zero_sub, sub_neg_eq_add]
  exact S.p_i a j h'

/-- The two comparisons between a split complex and the mapping cone compose to the identity of
the mapping cone. -/
theorem Splitting.inv_hom (S : Splitting φ M) (j a : ℤ) (h : j + (-1) = a) (h' : a + 1 = j) :
    S.inv j a h' ≫ S.hom j a h = 𝟙 _ := by
  rw [Splitting.hom, Splitting.inv]
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc,
    reassoc_of% (S.i₀_p₀ j), reassoc_of% (S.i₁_p₁ a j h'), reassoc_of% (S.i₀_p₁ a j h'),
    reassoc_of% (S.i₁_p₀ a j h'), Limits.zero_comp, Limits.comp_zero, sub_zero, zero_sub,
    sub_neg_eq_add]
  exact id_X φ a j h'

/-- The comparison from a split complex to the mapping cone anticommutes with the
differentials. -/
theorem Splitting.hom_d (S : Splitting φ M) (j a j' a' : ℤ) (h : j + (-1) = a)
    (h' : j' + (-1) = a') (hj : j + 1 = j') :
    S.hom j a h ≫ (mappingCone φ).d a a' = -(M.d j j' ≫ S.hom j' a' h') := by
  obtain rfl : j = a + 1 := by omega
  obtain rfl : a' = a + 1 := by omega
  subst hj
  rw [Splitting.hom, Splitting.hom]
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc, inr_f_d]
  rw [inl_v_d φ (a + 1) a (a + 1 + 1) h h']
  simp only [Preadditive.comp_sub]
  rw [reassoc_of% (S.p₀_d (a + 1)), reassoc_of% (S.d_p₁ a)]
  simp only [Preadditive.sub_comp, Category.assoc]
  abel

/-- A complex split along `φ` is isomorphic to the mapping cone of `φ` shifted by `-1`. -/
noncomputable def splitIso (S : Splitting φ M) : M ≅ (mappingCone φ)⟦(-1 : ℤ)⟧ :=
  HomologicalComplex.Hom.isoOfComponents
    (fun j => ⟨S.hom j (j + (-1)) rfl, S.inv j (j + (-1)) (by omega),
      S.hom_inv j _ rfl (by omega), S.inv_hom j _ rfl (by omega)⟩) (by
    rintro i j (rfl : i + 1 = j)
    have h := S.hom_d i (i + (-1)) (i + 1) (i + 1 + (-1)) rfl rfl rfl
    have hs : ((-1 : ℤ).negOnePow : ℤ) = -1 := rfl
    change S.hom i (i + -1) rfl ≫
      ((-1 : ℤ).negOnePow • (mappingCone φ).d (i + -1) (i + 1 + -1)) = _
    rw [Units.smul_def, hs, neg_smul, one_smul, Preadditive.comp_neg, h, neg_neg]
    rfl)

/-- The components of the isomorphism from a split complex to the shifted mapping cone. -/
theorem splitIso_hom_f (S : Splitting φ M) (j : ℤ) :
    (splitIso S).hom.f j = S.hom j (j + (-1)) rfl :=
  rfl

/-- The isomorphism from a split complex to the shifted mapping cone is natural: a chain map
between split complexes that is compatible with the projections, for morphisms `a`, `b`
forming a commutative square with the two morphisms along which the complexes are split,
corresponds to the map of mapping cones induced by that square. -/
theorem splitIso_hom_naturality {K' L' : CochainComplex C ℤ} {φ' : K' ⟶ L'}
    {M' : CochainComplex C ℤ} (S : Splitting φ M) (S' : Splitting φ' M') (f : M ⟶ M')
    (a : K ⟶ K') (b : L ⟶ L') (comm : φ ≫ b = a ≫ φ')
    (h₀ : ∀ j, f.f j ≫ S'.p₀ j = S.p₀ j ≫ a.f j)
    (h₁ : ∀ j c, c + 1 = j → f.f j ≫ S'.p₁ j c = S.p₁ j c ≫ b.f c) :
    f ≫ (splitIso S').hom = (splitIso S).hom ≫ (map φ φ' a b comm)⟦(-1 : ℤ)⟧' := by
  ext j
  change f.f j ≫ S'.hom j (j + (-1)) rfl = S.hom j (j + (-1)) rfl ≫ (map φ φ' a b comm).f (j + -1)
  rw [Splitting.hom, Splitting.hom, map]
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc, inl_v_desc_f,
    inr_f_desc_f, HomComplex.Cochain.zero_cochain_comp_v, HomComplex.Cochain.ofHom_v,
    HomologicalComplex.comp_f]
  rw [reassoc_of% (h₀ j), reassoc_of% (h₁ j (j + -1) (by omega))]

end CochainComplex.mappingCone

namespace BarNatan

universe v u

variable {n : ℕ} {C : Type u} [Category.{v} C] [Preadditive C]

/-- The vertex of the cube with one more coordinate obtained from the vertex `s` by putting
`b` at the last coordinate. -/
def cubeSnoc (s : Fin n → Bool) (b : Bool) : Fin (n + 1) → Bool :=
  Fin.snoc (α := fun _ => Bool) s b

/-- The coordinates of `cubeSnoc s b` other than the last are those of `s`. -/
theorem cubeSnoc_castSucc (s : Fin n → Bool) (b : Bool) (i : Fin n) :
    cubeSnoc s b i.castSucc = s i :=
  Fin.snoc_castSucc (α := fun _ => Bool) b s i

/-- The last coordinate of `cubeSnoc s b` is `b`. -/
theorem cubeSnoc_last (s : Fin n → Bool) (b : Bool) : cubeSnoc s b (Fin.last n) = b :=
  Fin.snoc_last (α := fun _ => Bool) b s

/-- Every vertex of the cube with one more coordinate is obtained from its first coordinates
and its last coordinate. -/
theorem cubeSnoc_init (S : Fin (n + 1) → Bool) :
    cubeSnoc (fun i => S i.castSucc) (S (Fin.last n)) = S :=
  Fin.snoc_init_self (α := fun _ => Bool) S

/-- A vertex `cubeSnoc s b` determines `s` and `b`. -/
theorem cubeSnoc_inj {s s' : Fin n → Bool} {b b' : Bool} :
    cubeSnoc s b = cubeSnoc s' b' ↔ s = s' ∧ b = b' := by
  constructor
  · intro h
    refine ⟨funext fun i => ?_, ?_⟩
    · have := congrFun h i.castSucc
      rwa [cubeSnoc_castSucc, cubeSnoc_castSucc] at this
    · have := congrFun h (Fin.last n)
      rwa [cubeSnoc_last, cubeSnoc_last] at this
  · rintro ⟨rfl, rfl⟩; rfl

/-- The height of `cubeSnoc s b` is the height of `s`, plus one if `b = 1`. -/
theorem cubeHeight_cubeSnoc (s : Fin n → Bool) (b : Bool) :
    cubeHeight (cubeSnoc s b) = cubeHeight s + b.toNat := by
  unfold cubeHeight
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp only [cubeSnoc_castSucc, cubeSnoc_last]
  cases b <;> simp

/-- Changing a coordinate other than the last of `cubeSnoc s b`. -/
theorem cubeSnoc_update (s : Fin n → Bool) (b : Bool) (c : Fin n) (x : Bool) :
    cubeSnoc (Function.update s c x) b = Function.update (cubeSnoc s b) c.castSucc x :=
  Fin.snoc_update (α := fun _ => Bool) b s c x

/-- Changing the last coordinate of `cubeSnoc s b`. -/
theorem update_cubeSnoc_last (s : Fin n → Bool) (b x : Bool) :
    Function.update (cubeSnoc s b) (Fin.last n) x = cubeSnoc s x :=
  Fin.update_snoc_last (α := fun _ => Bool) b s x

/-- The edges of the cube with one more coordinate between two vertices with the same last
coordinate are the edges of the cube between their first coordinates. -/
theorem isCubeEdge_cubeSnoc {s s' : Fin n → Bool} (b : Bool) :
    IsCubeEdge (cubeSnoc s b) (cubeSnoc s' b) ↔ IsCubeEdge s s' := by
  unfold IsCubeEdge
  rw [Fin.forall_fin_succ', cubeHeight_cubeSnoc, cubeHeight_cubeSnoc]
  simp only [cubeSnoc_castSucc, cubeSnoc_last]
  constructor
  · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, id⟩, by omega⟩

/-- The edges of the cube with one more coordinate that change the last coordinate keep the
others. -/
theorem isCubeEdge_cubeSnoc_false_true {s s' : Fin n → Bool} :
    IsCubeEdge (cubeSnoc s false) (cubeSnoc s' true) ↔ s = s' := by
  unfold IsCubeEdge
  rw [Fin.forall_fin_succ', cubeHeight_cubeSnoc, cubeHeight_cubeSnoc]
  simp only [cubeSnoc_castSucc, cubeSnoc_last]
  constructor
  · rintro ⟨⟨h1, _⟩, h2⟩
    exact eq_of_le_of_cubeHeight_le h1 (by simpa using h2.le)
  · rintro rfl
    exact ⟨⟨fun _ h => h, fun _ => trivial⟩, by simp⟩

/-- No edge of the cube changes a coordinate from `1` to `0`. -/
theorem not_isCubeEdge_cubeSnoc_true_false {s s' : Fin n → Bool} :
    ¬ IsCubeEdge (cubeSnoc s true) (cubeSnoc s' false) := by
  intro h
  have := h.1 (Fin.last n) (cubeSnoc_last s true)
  rw [cubeSnoc_last] at this
  exact Bool.noConfusion this


/-- The sign of an edge of the cube with one more coordinate that keeps the last coordinate
`b`, for an order of the coordinates in which the last one comes first: the sign of the
corresponding edge of the smaller cube, reversed if `b = 1`. -/
theorem cubeSign_cubeSnoc (lo' : LinearOrder (Fin (n + 1))) (lo : LinearOrder (Fin n))
    (hlo : ∀ i j : Fin n, lo'.lt i.castSucc j.castSucc ↔ lo.lt i j)
    (hlast : ∀ i : Fin n, lo'.lt (Fin.last n) i.castSucc) {s s' : Fin n → Bool}
    (h : IsCubeEdge s s') (b : Bool) :
    cubeSign lo' (cubeSnoc s b) (cubeSnoc s' b) = (if b then -1 else 1) * cubeSign lo s s' := by
  obtain ⟨c, hc, rfl⟩ := h.exists_update
  rw [cubeSnoc_update, cubeSign_update lo' (by rw [cubeSnoc_castSucc]; exact hc),
    cubeSign_update lo hc]
  have hcard : (Finset.univ.filter fun i => cubeSnoc s b i = true ∧ lo'.lt i c.castSucc).card
      = (Finset.univ.filter fun i => s i = true ∧ lo.lt i c).card + b.toNat := by
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
    simp only [cubeSnoc_castSucc, cubeSnoc_last, hlo, hlast]
    cases b <;> simp
  rw [hcard]
  cases b <;> simp [pow_succ]

/-- The sign of an edge of the cube with one more coordinate that changes the last coordinate,
for an order of the coordinates in which the last one comes first, is `+1`. -/
theorem cubeSign_cubeSnoc_false_true (lo' : LinearOrder (Fin (n + 1)))
    (hlast : ∀ i : Fin n, lo'.lt (Fin.last n) i.castSucc) (s : Fin n → Bool) :
    cubeSign lo' (cubeSnoc s false) (cubeSnoc s true) = 1 := by
  rw [← update_cubeSnoc_last s false true, cubeSign_update lo' (cubeSnoc_last s false)]
  have hempty : (Finset.univ.filter fun i => cubeSnoc s false i = true ∧
      lo'.lt i (Fin.last n)) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_and]
    intro _ hlt
    induction i using Fin.lastCases with
    | last => exact @lt_irrefl _ lo'.toPreorder _ hlt
    | cast i => exact @lt_asymm _ lo'.toPreorder _ _ hlt (hlast i)
  rw [hempty, Finset.card_empty, pow_zero]

/-- The entry of the identity matrix of the cube with one more coordinate between two vertices
with the same last coordinate is the entry of the identity matrix of the face. -/
theorem cubeDelta_cubeSnoc (X : (Fin (n + 1) → Bool) → C) (b : Bool) (s s' : Fin n → Bool) :
    cubeDelta X (cubeSnoc s b) (cubeSnoc s' b) = cubeDelta (fun s => X (cubeSnoc s b)) s s' := by
  by_cases h : s = s'
  · subst h
    rw [cubeDelta_self, cubeDelta_self]
  · rw [cubeDelta_of_ne _ h, cubeDelta_of_ne _ (fun h' => h (cubeSnoc_inj.1 h').1)]

/-- The entry of the identity matrix of the cube with one more coordinate between two vertices
with different last coordinates is zero. -/
theorem cubeDelta_cubeSnoc_of_ne (X : (Fin (n + 1) → Bool) → C) {b b' : Bool} (hb : b ≠ b')
    (s s' : Fin n → Bool) : cubeDelta X (cubeSnoc s b) (cubeSnoc s' b') = 0 :=
  cubeDelta_of_ne _ (fun h' => hb (cubeSnoc_inj.1 h').2)

/-- The signed edge maps of the cube with one more coordinate between vertices with the same
last coordinate `b`, for an order of the coordinates in which the last one comes first: the
signed edge maps of the face, reversed if `b = 1`. -/
theorem cubeEdge_cubeSnoc {X : (Fin (n + 1) → Bool) → C} (e : ∀ s s', X s ⟶ X s')
    (lo' : LinearOrder (Fin (n + 1))) (lo : LinearOrder (Fin n))
    (hlo : ∀ i j : Fin n, lo'.lt i.castSucc j.castSucc ↔ lo.lt i j)
    (hlast : ∀ i : Fin n, lo'.lt (Fin.last n) i.castSucc) (b : Bool) (s s' : Fin n → Bool) :
    cubeEdge e lo' (cubeSnoc s b) (cubeSnoc s' b) =
      (if b then (-1 : ℤ) else 1) • cubeEdge (X := fun s => X (cubeSnoc s b))
        (fun s s' => e (cubeSnoc s b) (cubeSnoc s' b)) lo s s' := by
  by_cases h : IsCubeEdge s s'
  · rw [cubeEdge_eq e lo' ((isCubeEdge_cubeSnoc b).2 h), cubeEdge_eq _ lo h,
      cubeSign_cubeSnoc lo' lo hlo hlast h b, smul_smul]
  · rw [cubeEdge_eq_zero e lo' (fun h' => h ((isCubeEdge_cubeSnoc b).1 h')),
      cubeEdge_eq_zero _ lo h, smul_zero]

/-- The signed edge maps of the cube with one more coordinate from a vertex with last
coordinate `0` to a vertex with last coordinate `1`, for an order of the coordinates in which
the last one comes first: the maps along the edges that change the last coordinate. -/
theorem cubeEdge_cubeSnoc_false_true {X : (Fin (n + 1) → Bool) → C} (e : ∀ s s', X s ⟶ X s')
    (lo' : LinearOrder (Fin (n + 1)))
    (hlast : ∀ i : Fin n, lo'.lt (Fin.last n) i.castSucc) (s s' : Fin n → Bool) :
    cubeEdge e lo' (cubeSnoc s false) (cubeSnoc s' true) =
      e (cubeSnoc s false) (cubeSnoc s true) ≫
        cubeDelta (fun s => X (cubeSnoc s true)) s s' := by
  by_cases h : s = s'
  · subst h
    rw [cubeEdge_eq e lo' (isCubeEdge_cubeSnoc_false_true.2 rfl),
      cubeSign_cubeSnoc_false_true lo' hlast, one_smul, cubeDelta_self, Category.comp_id]
  · rw [cubeEdge_eq_zero e lo' (fun h' => h (isCubeEdge_cubeSnoc_false_true.1 h')),
      cubeDelta_of_ne _ h, Limits.comp_zero]

/-- The signed edge maps of the cube with one more coordinate from a vertex with last
coordinate `1` to a vertex with last coordinate `0` are zero. -/
theorem cubeEdge_cubeSnoc_true_false {X : (Fin (n + 1) → Bool) → C} (e : ∀ s s', X s ⟶ X s')
    (lo' : LinearOrder (Fin (n + 1))) (s s' : Fin n → Bool) :
    cubeEdge e lo' (cubeSnoc s true) (cubeSnoc s' false) = 0 :=
  cubeEdge_eq_zero e lo' not_isCubeEdge_cubeSnoc_true_false

/-- A vertex with last coordinate `0` lies in a layer of the cube with one more coordinate
exactly when its first coordinates lie in the same layer of the smaller cube. -/
theorem cubeSnoc_false_mem_cubeLayer (s : Fin n → Bool) (shift j : ℤ) :
    cubeSnoc s false ∈ cubeLayer (Fin (n + 1)) shift j ↔ s ∈ cubeLayer (Fin n) shift j := by
  simp only [cubeLayer, Finset.mem_filter, Finset.mem_univ, true_and, cubeHeight_cubeSnoc]
  simp

/-- A vertex with last coordinate `1` lies in a layer of the cube with one more coordinate
exactly when its first coordinates lie in the previous layer of the smaller cube. -/
theorem cubeSnoc_true_mem_cubeLayer (s : Fin n → Bool) (shift : ℤ) {j a : ℤ} (h : a + 1 = j) :
    cubeSnoc s true ∈ cubeLayer (Fin (n + 1)) shift j ↔ s ∈ cubeLayer (Fin n) shift a := by
  simp only [cubeLayer, Finset.mem_filter, Finset.mem_univ, true_and, cubeHeight_cubeSnoc]
  simp only [Bool.toNat_true, Nat.cast_add, Nat.cast_one]
  omega


omit [Preadditive C] in
/-- The faces of a commutative cube on which the last coordinate is constant are commutative
cubes. -/
theorem IsCommCube.face {X : (Fin (n + 1) → Bool) → C} {e : ∀ s s', X s ⟶ X s'}
    (he : IsCommCube e) (b : Bool) :
    IsCommCube (X := fun s => X (cubeSnoc s b))
      (fun s s' => e (cubeSnoc s b) (cubeSnoc s' b)) :=
  fun _ _ _ _ h1 h2 h3 h4 => he _ _ _ _ ((isCubeEdge_cubeSnoc b).2 h1)
    ((isCubeEdge_cubeSnoc b).2 h2) ((isCubeEdge_cubeSnoc b).2 h3) ((isCubeEdge_cubeSnoc b).2 h4)

omit [Preadditive C] in
/-- The maps of a commutative cube along the edges that change the last coordinate form a
morphism of cubes from the face where the last coordinate is `0` to the face where it is
`1`. -/
theorem IsCommCube.isCubeHom_cross {X : (Fin (n + 1) → Bool) → C} {e : ∀ s s', X s ⟶ X s'}
    (he : IsCommCube e) :
    IsCubeHom (X := fun s => X (cubeSnoc s false)) (X' := fun s => X (cubeSnoc s true))
      (fun s s' => e (cubeSnoc s false) (cubeSnoc s' false))
      (fun s s' => e (cubeSnoc s true) (cubeSnoc s' true))
      (fun s => e (cubeSnoc s false) (cubeSnoc s true)) :=
  fun _ _ h => he _ _ _ _ ((isCubeEdge_cubeSnoc false).2 h) (isCubeEdge_cubeSnoc_false_true.2 rfl)
    (isCubeEdge_cubeSnoc_false_true.2 rfl) ((isCubeEdge_cubeSnoc true).2 h)

/-- The matrix projecting a chain object of the formal complex of a cube onto the summands at
the vertices with last coordinate `b`, listed as the vertices of a layer of the face. -/
def cubeFaceProj (X : (Fin (n + 1) → Bool) → C) (b : Bool)
    (so' : LinearOrder (Fin (n + 1) → Bool)) (so : LinearOrder (Fin n → Bool))
    (shift j a : ℤ) : cubeObj X so' shift j ⟶ cubeObj (fun s => X (cubeSnoc s b)) so shift a :=
  cubeMatrix (Y := fun s => X (cubeSnoc s b)) (fun S s => cubeDelta X S (cubeSnoc s b))
    so' shift j so shift a

/-- The matrix including the summands at the vertices with last coordinate `b`, listed as the
vertices of a layer of the face, into a chain object of the formal complex of a cube. -/
def cubeFaceIncl (X : (Fin (n + 1) → Bool) → C) (b : Bool)
    (so' : LinearOrder (Fin (n + 1) → Bool)) (so : LinearOrder (Fin n → Bool))
    (shift a j : ℤ) : cubeObj (fun s => X (cubeSnoc s b)) so shift a ⟶ cubeObj X so' shift j :=
  cubeMatrix (X := fun s => X (cubeSnoc s b)) (fun s S => cubeDelta X (cubeSnoc s b) S)
    so shift a so' shift j

/-- A sum over a set of vertices of a face, weighted by the row of the identity matrix of the
big cube at a vertex of that face, picks out one term. -/
theorem sum_cubeDelta_cubeSnoc_comp (X : (Fin (n + 1) → Bool) → C) (b : Bool)
    {L : Finset (Fin n → Bool)} {s₀ : Fin n → Bool} (hs : s₀ ∈ L) {Y : C}
    (m : ∀ s, X (cubeSnoc s b) ⟶ Y) :
    ∑ s ∈ L, cubeDelta X (cubeSnoc s₀ b) (cubeSnoc s b) ≫ m s = m s₀ := by
  simp only [cubeDelta_cubeSnoc]
  exact sum_cubeDelta_comp (fun s => X (cubeSnoc s b)) hs m

/-- A sum over a set of vertices of a face, weighted by the row of the identity matrix of the
big cube at a vertex of the other face, is zero. -/
theorem sum_cubeDelta_cubeSnoc_comp_of_ne (X : (Fin (n + 1) → Bool) → C) {b b' : Bool}
    (hb : b' ≠ b) (L : Finset (Fin n → Bool)) (s₀ : Fin n → Bool) {Y : C}
    (m : ∀ s, X (cubeSnoc s b) ⟶ Y) :
    ∑ s ∈ L, cubeDelta X (cubeSnoc s₀ b') (cubeSnoc s b) ≫ m s = 0 :=
  Finset.sum_eq_zero fun s _ => by
    rw [cubeDelta_cubeSnoc_of_ne X hb, Limits.zero_comp]

/-- Including a face and projecting back onto it is the identity. -/
theorem cubeFaceIncl_comp_cubeFaceProj (X : (Fin (n + 1) → Bool) → C) (b : Bool)
    (so' : LinearOrder (Fin (n + 1) → Bool)) (so : LinearOrder (Fin n → Bool))
    (shift j a : ℤ)
    (hmem : ∀ s, s ∈ cubeLayer (Fin n) shift a → cubeSnoc s b ∈ cubeLayer (Fin (n + 1)) shift j) :
    cubeFaceIncl X b so' so shift a j ≫ cubeFaceProj X b so' so shift j a = 𝟙 _ := by
  rw [cubeFaceIncl, cubeFaceProj, cubeMatrix_comp, ← cubeMatrix_cubeDelta]
  refine cubeMatrix_congr fun s hs t _ => ?_
  rw [sum_cubeDelta_comp X (hmem s hs) (fun T => cubeDelta X T (cubeSnoc t b)),
    cubeDelta_cubeSnoc]

/-- Including a face and projecting onto the other face is zero. -/
theorem cubeFaceIncl_comp_cubeFaceProj_of_ne (X : (Fin (n + 1) → Bool) → C) {b b' : Bool}
    (hb : b ≠ b') (so' : LinearOrder (Fin (n + 1) → Bool)) (so : LinearOrder (Fin n → Bool))
    (shift j a a' : ℤ)
    (hmem : ∀ s, s ∈ cubeLayer (Fin n) shift a → cubeSnoc s b ∈ cubeLayer (Fin (n + 1)) shift j) :
    cubeFaceIncl X b so' so shift a j ≫ cubeFaceProj X b' so' so shift j a' = 0 := by
  rw [cubeFaceIncl, cubeFaceProj, cubeMatrix_comp, ← cubeMatrix_zero]
  refine cubeMatrix_congr fun s hs t _ => ?_
  rw [sum_cubeDelta_comp X (hmem s hs) (fun T => cubeDelta X T (cubeSnoc t b')),
    cubeDelta_cubeSnoc_of_ne X hb]

/-- A chain object of the formal complex of a cube is the direct sum of its parts on the two
faces on which the last coordinate is constant. -/
theorem cubeFaceProj_comp_cubeFaceIncl_add (X : (Fin (n + 1) → Bool) → C)
    (so' : LinearOrder (Fin (n + 1) → Bool)) (so : LinearOrder (Fin n → Bool))
    (shift : ℤ) {j a : ℤ} (h : a + 1 = j) :
    cubeFaceProj X false so' so shift j j ≫ cubeFaceIncl X false so' so shift j j +
      cubeFaceProj X true so' so shift j a ≫ cubeFaceIncl X true so' so shift a j = 𝟙 _ := by
  rw [cubeFaceIncl, cubeFaceProj, cubeFaceIncl, cubeFaceProj, cubeMatrix_comp, cubeMatrix_comp,
    cubeMatrix_add, ← cubeMatrix_cubeDelta]
  refine cubeMatrix_congr fun S hS T _ => ?_
  obtain ⟨s₀, b, rfl⟩ : ∃ s₀ b, S = cubeSnoc s₀ b := ⟨_, _, (cubeSnoc_init S).symm⟩
  cases b
  · rw [sum_cubeDelta_cubeSnoc_comp X false ((cubeSnoc_false_mem_cubeLayer s₀ shift j).1 hS)
        (fun s => cubeDelta X (cubeSnoc s false) T),
      sum_cubeDelta_cubeSnoc_comp_of_ne X (by decide) _ s₀
        (fun s => cubeDelta X (cubeSnoc s true) T), add_zero]
  · rw [sum_cubeDelta_cubeSnoc_comp X true ((cubeSnoc_true_mem_cubeLayer s₀ shift h).1 hS)
        (fun s => cubeDelta X (cubeSnoc s true) T),
      sum_cubeDelta_cubeSnoc_comp_of_ne X (by decide) _ s₀
        (fun s => cubeDelta X (cubeSnoc s false) T), zero_add]


/-- The projection onto the face where the last coordinate is `0` commutes with the
differentials, for an order of the coordinates in which the last one comes first. -/
theorem cubeFaceProj_false_comp_cubeD {X : (Fin (n + 1) → Bool) → C} (e : ∀ s s', X s ⟶ X s')
    (lo' : LinearOrder (Fin (n + 1))) (lo : LinearOrder (Fin n))
    (hlo : ∀ i j : Fin n, lo'.lt i.castSucc j.castSucc ↔ lo.lt i j)
    (hlast : ∀ i : Fin n, lo'.lt (Fin.last n) i.castSucc)
    (so' : LinearOrder (Fin (n + 1) → Bool)) (so : LinearOrder (Fin n → Bool)) (shift j : ℤ) :
    cubeFaceProj X false so' so shift j j ≫
        cubeD (X := fun s => X (cubeSnoc s false))
          (fun s s' => e (cubeSnoc s false) (cubeSnoc s' false)) lo so shift j
      = cubeD e lo' so' shift j ≫ cubeFaceProj X false so' so shift (j + 1) (j + 1) := by
  rw [cubeD_eq_cubeMatrix, cubeD_eq_cubeMatrix, cubeFaceProj, cubeFaceProj, cubeMatrix_comp,
    cubeMatrix_comp]
  refine cubeMatrix_congr fun S hS t ht => ?_
  rw [sum_comp_cubeDelta X ((cubeSnoc_false_mem_cubeLayer t shift (j + 1)).2 ht)
    (fun T => cubeEdge e lo' S T)]
  obtain ⟨s₀, b, rfl⟩ : ∃ s₀ b, S = cubeSnoc s₀ b := ⟨_, _, (cubeSnoc_init S).symm⟩
  cases b
  · rw [sum_cubeDelta_cubeSnoc_comp X false ((cubeSnoc_false_mem_cubeLayer s₀ shift j).1 hS)
        (fun s => cubeEdge (X := fun s => X (cubeSnoc s false))
          (fun s s' => e (cubeSnoc s false) (cubeSnoc s' false)) lo s t),
      cubeEdge_cubeSnoc e lo' lo hlo hlast false]
    simp
  · rw [sum_cubeDelta_cubeSnoc_comp_of_ne X (by decide) _ s₀
        (fun s => cubeEdge (X := fun s => X (cubeSnoc s false))
          (fun s s' => e (cubeSnoc s false) (cubeSnoc s' false)) lo s t),
      cubeEdge_cubeSnoc_true_false]

/-- The differential of the formal complex of a cube followed by the projection onto the face
where the last coordinate is `1`, for an order of the coordinates in which the last one comes
first: on the face where the last coordinate is `0` it is the map along the edges that change
the last coordinate, and on the other face it is minus the differential of that face. -/
theorem cubeD_comp_cubeFaceProj_true {X : (Fin (n + 1) → Bool) → C} (e : ∀ s s', X s ⟶ X s')
    (lo' : LinearOrder (Fin (n + 1))) (lo : LinearOrder (Fin n))
    (hlo : ∀ i j : Fin n, lo'.lt i.castSucc j.castSucc ↔ lo.lt i j)
    (hlast : ∀ i : Fin n, lo'.lt (Fin.last n) i.castSucc)
    (so' : LinearOrder (Fin (n + 1) → Bool)) (so : LinearOrder (Fin n → Bool)) (shift a : ℤ) :
    cubeD e lo' so' shift (a + 1) ≫ cubeFaceProj X true so' so shift (a + 1 + 1) (a + 1)
      = cubeFaceProj X false so' so shift (a + 1) (a + 1) ≫
          cubeObjMap (X := fun s => X (cubeSnoc s false)) (X' := fun s => X (cubeSnoc s true))
            (fun s => e (cubeSnoc s false) (cubeSnoc s true)) so shift (a + 1)
        - cubeFaceProj X true so' so shift (a + 1) a ≫
          cubeD (X := fun s => X (cubeSnoc s true))
            (fun s s' => e (cubeSnoc s true) (cubeSnoc s' true)) lo so shift a := by
  rw [cubeD_eq_cubeMatrix, cubeD_eq_cubeMatrix, cubeObjMap_eq_cubeMatrix, cubeFaceProj,
    cubeFaceProj, cubeFaceProj, cubeMatrix_comp, cubeMatrix_comp, cubeMatrix_comp,
    cubeMatrix_sub]
  refine cubeMatrix_congr fun S hS t ht => ?_
  rw [sum_comp_cubeDelta X ((cubeSnoc_true_mem_cubeLayer t shift rfl).2 ht)
    (fun T => cubeEdge e lo' S T)]
  obtain ⟨s₀, b, rfl⟩ : ∃ s₀ b, S = cubeSnoc s₀ b := ⟨_, _, (cubeSnoc_init S).symm⟩
  cases b
  · rw [sum_cubeDelta_cubeSnoc_comp X false
        ((cubeSnoc_false_mem_cubeLayer s₀ shift (a + 1)).1 hS)
        (fun s => e (cubeSnoc s false) (cubeSnoc s true) ≫
          cubeDelta (fun s => X (cubeSnoc s true)) s t),
      sum_cubeDelta_cubeSnoc_comp_of_ne X (by decide) _ s₀
        (fun s => cubeEdge (X := fun s => X (cubeSnoc s true))
          (fun s s' => e (cubeSnoc s true) (cubeSnoc s' true)) lo s t),
      sub_zero, cubeEdge_cubeSnoc_false_true e lo' hlast]
  · rw [sum_cubeDelta_cubeSnoc_comp X true ((cubeSnoc_true_mem_cubeLayer s₀ shift rfl).1 hS)
        (fun s => cubeEdge (X := fun s => X (cubeSnoc s true))
          (fun s s' => e (cubeSnoc s true) (cubeSnoc s' true)) lo s t),
      sum_cubeDelta_cubeSnoc_comp_of_ne X (by decide) _ s₀
        (fun s => e (cubeSnoc s false) (cubeSnoc s true) ≫
          cubeDelta (fun s => X (cubeSnoc s true)) s t),
      zero_sub, cubeEdge_cubeSnoc e lo' lo hlo hlast true]
    simp


/-- The additive closure of a preadditive category has binary biproducts. -/
instance instHasBinaryBiproductsMat : Limits.HasBinaryBiproducts (Mat_ C) :=
  Limits.hasBinaryBiproducts_of_finite_biproducts _

open CochainComplex

/-- The chain map from the formal complex of the face of a commutative cube where the last
coordinate is `0` to the formal complex of the face where it is `1`, induced by the edges that
change the last coordinate. -/
noncomputable def cubeFaceMap {X : (Fin (n + 1) → Bool) → C} {e : ∀ s s', X s ⟶ X s'}
    (he : IsCommCube e) (lo : LinearOrder (Fin n)) (so : LinearOrder (Fin n → Bool))
    (shift : ℤ) :
    cubeComplex _ (he.face false) lo so shift ⟶ cubeComplex _ (he.face true) lo so shift :=
  cubeComplexMap (he.face false) (he.face true) he.isCubeHom_cross lo so shift

/-- The formal complex of a commutative cube, for an order of the coordinates in which the last
one comes first, is split along the chain map between the formal complexes of its two faces
on which the last coordinate is constant. -/
noncomputable def cubeSplitting {X : (Fin (n + 1) → Bool) → C} {e : ∀ s s', X s ⟶ X s'}
    (he : IsCommCube e) (lo' : LinearOrder (Fin (n + 1))) (lo : LinearOrder (Fin n))
    (hlo : ∀ i j : Fin n, lo'.lt i.castSucc j.castSucc ↔ lo.lt i j)
    (hlast : ∀ i : Fin n, lo'.lt (Fin.last n) i.castSucc)
    (so' : LinearOrder (Fin (n + 1) → Bool)) (so : LinearOrder (Fin n → Bool)) (shift : ℤ) :
    mappingCone.Splitting (cubeFaceMap he lo so shift) (cubeComplex e he lo' so' shift) where
  p₀ j := cubeFaceProj X false so' so shift j j
  i₀ j := cubeFaceIncl X false so' so shift j j
  p₁ j a := cubeFaceProj X true so' so shift j a
  i₁ a j := cubeFaceIncl X true so' so shift a j
  i₀_p₀ j := cubeFaceIncl_comp_cubeFaceProj X false so' so shift j j
    (fun s hs => (cubeSnoc_false_mem_cubeLayer s shift j).2 hs)
  i₁_p₁ a j h := cubeFaceIncl_comp_cubeFaceProj X true so' so shift j a
    (fun s hs => (cubeSnoc_true_mem_cubeLayer s shift h).2 hs)
  i₀_p₁ a j _ := cubeFaceIncl_comp_cubeFaceProj_of_ne X (b := false) (b' := true) (by decide)
    so' so shift j j a (fun s hs => (cubeSnoc_false_mem_cubeLayer s shift j).2 hs)
  i₁_p₀ a j h := cubeFaceIncl_comp_cubeFaceProj_of_ne X (b := true) (b' := false) (by decide)
    so' so shift j a j (fun s hs => (cubeSnoc_true_mem_cubeLayer s shift h).2 hs)
  p_i a j h := cubeFaceProj_comp_cubeFaceIncl_add X so' so shift h
  p₀_d j := by
    rw [cubeComplex_d, cubeComplex_d]
    exact cubeFaceProj_false_comp_cubeD e lo' lo hlo hlast so' so shift j
  d_p₁ a := by
    rw [cubeComplex_d, cubeComplex_d]
    exact cubeD_comp_cubeFaceProj_true e lo' lo hlo hlast so' so shift a

/-- The formal complex of a commutative cube with `n + 1` coordinates, for an order of the
coordinates in which the last one comes first, is isomorphic to the mapping cone, shifted by
`-1`, of the chain map from the formal complex of the face where the last coordinate is `0`
to the formal complex of the face where it is `1`. -/
noncomputable def cubeComplexConeIso {X : (Fin (n + 1) → Bool) → C} {e : ∀ s s', X s ⟶ X s'}
    (he : IsCommCube e) (lo' : LinearOrder (Fin (n + 1))) (lo : LinearOrder (Fin n))
    (hlo : ∀ i j : Fin n, lo'.lt i.castSucc j.castSucc ↔ lo.lt i j)
    (hlast : ∀ i : Fin n, lo'.lt (Fin.last n) i.castSucc)
    (so' : LinearOrder (Fin (n + 1) → Bool)) (so : LinearOrder (Fin n → Bool)) (shift : ℤ) :
    cubeComplex e he lo' so' shift ≅ (mappingCone (cubeFaceMap he lo so shift))⟦(-1 : ℤ)⟧ :=
  mappingCone.splitIso (cubeSplitting he lo' lo hlo hlast so' so shift)

omit [Preadditive C] in
/-- A morphism of cubes restricts to a morphism between the faces on which the last coordinate
is constant. -/
theorem IsCubeHom.face {X X' : (Fin (n + 1) → Bool) → C} {e : ∀ s s', X s ⟶ X s'}
    {e' : ∀ s s', X' s ⟶ X' s'} {β : ∀ s, X s ⟶ X' s} (hβ : IsCubeHom e e' β) (b : Bool) :
    IsCubeHom (X := fun s => X (cubeSnoc s b)) (X' := fun s => X' (cubeSnoc s b))
      (fun s s' => e (cubeSnoc s b) (cubeSnoc s' b))
      (fun s s' => e' (cubeSnoc s b) (cubeSnoc s' b)) (fun s => β (cubeSnoc s b)) :=
  fun _ _ h => hβ _ _ ((isCubeEdge_cubeSnoc b).2 h)

/-- The chain map induced by a morphism of cubes depends only on the morphisms at the
vertices. -/
theorem cubeComplexMap_congr {ι : Type} [Fintype ι] [DecidableEq ι] {X X' : (ι → Bool) → C}
    {e : ∀ s s', X s ⟶ X s'} (he : IsCommCube e) {e' : ∀ s s', X' s ⟶ X' s'}
    (he' : IsCommCube e') {α α' : ∀ s, X s ⟶ X' s} (hα : IsCubeHom e e' α)
    (hα' : IsCubeHom e e' α') (h : ∀ s, α s = α' s) (lo : LinearOrder ι)
    (so : LinearOrder (ι → Bool)) (shift : ℤ) :
    cubeComplexMap he he' hα lo so shift = cubeComplexMap he he' hα' lo so shift := by
  obtain rfl : α = α' := funext h
  rfl

/-- The chain maps between the formal complexes of the two faces of a cube commute with the
chain maps induced on the faces by a morphism of cubes. -/
theorem cubeFaceMap_comp_cubeComplexMap {X X' : (Fin (n + 1) → Bool) → C}
    {e : ∀ s s', X s ⟶ X s'} (he : IsCommCube e) {e' : ∀ s s', X' s ⟶ X' s'}
    (he' : IsCommCube e') {β : ∀ s, X s ⟶ X' s} (hβ : IsCubeHom e e' β)
    (lo : LinearOrder (Fin n)) (so : LinearOrder (Fin n → Bool)) (shift : ℤ) :
    cubeFaceMap he lo so shift ≫
        cubeComplexMap (he.face true) (he'.face true) (hβ.face true) lo so shift
      = cubeComplexMap (he.face false) (he'.face false) (hβ.face false) lo so shift ≫
        cubeFaceMap he' lo so shift := by
  rw [cubeFaceMap, cubeFaceMap, cubeComplexMap_comp, cubeComplexMap_comp]
  exact cubeComplexMap_congr _ _ _ _ (fun s => hβ _ _ (isCubeEdge_cubeSnoc_false_true.2 rfl))
    lo so shift

/-- The diagonal matrix of a family of morphisms between the objects of two cubes commutes with
the projections onto the faces on which the last coordinate is constant. -/
theorem cubeObjMap_comp_cubeFaceProj {X X' : (Fin (n + 1) → Bool) → C} (β : ∀ s, X s ⟶ X' s)
    (b : Bool) (so' : LinearOrder (Fin (n + 1) → Bool)) (so : LinearOrder (Fin n → Bool))
    (shift j a : ℤ)
    (hmem : ∀ s, cubeSnoc s b ∈ cubeLayer (Fin (n + 1)) shift j → s ∈ cubeLayer (Fin n) shift a) :
    cubeObjMap β so' shift j ≫ cubeFaceProj X' b so' so shift j a
      = cubeFaceProj X b so' so shift j a ≫
        cubeObjMap (X := fun s => X (cubeSnoc s b)) (X' := fun s => X' (cubeSnoc s b))
          (fun s => β (cubeSnoc s b)) so shift a := by
  rw [cubeObjMap_eq_cubeMatrix, cubeObjMap_eq_cubeMatrix, cubeFaceProj, cubeFaceProj,
    cubeMatrix_comp, cubeMatrix_comp]
  refine cubeMatrix_congr fun S hS t _ => ?_
  simp only [Category.assoc]
  rw [← Preadditive.comp_sum, sum_cubeDelta_comp X' hS (fun T => cubeDelta X' T (cubeSnoc t b))]
  obtain ⟨s₀, b', rfl⟩ : ∃ s₀ b', S = cubeSnoc s₀ b' := ⟨_, _, (cubeSnoc_init S).symm⟩
  by_cases hb : b' = b
  · subst hb
    rw [sum_cubeDelta_cubeSnoc_comp X b' (hmem s₀ hS)
        (fun s => β (cubeSnoc s b') ≫ cubeDelta (fun s => X' (cubeSnoc s b')) s t),
      cubeDelta_cubeSnoc]
  · rw [sum_cubeDelta_cubeSnoc_comp_of_ne X hb, cubeDelta_cubeSnoc_of_ne X' hb,
      Limits.comp_zero]

/-- The isomorphism between the formal complex of a cube and the shifted mapping cone of the
chain map between the formal complexes of its two faces is natural in the cube. -/
theorem cubeComplexConeIso_hom_naturality {X X' : (Fin (n + 1) → Bool) → C}
    {e : ∀ s s', X s ⟶ X s'} (he : IsCommCube e) {e' : ∀ s s', X' s ⟶ X' s'}
    (he' : IsCommCube e') {β : ∀ s, X s ⟶ X' s} (hβ : IsCubeHom e e' β)
    (lo' : LinearOrder (Fin (n + 1))) (lo : LinearOrder (Fin n))
    (hlo : ∀ i j : Fin n, lo'.lt i.castSucc j.castSucc ↔ lo.lt i j)
    (hlast : ∀ i : Fin n, lo'.lt (Fin.last n) i.castSucc)
    (so' : LinearOrder (Fin (n + 1) → Bool)) (so : LinearOrder (Fin n → Bool)) (shift : ℤ) :
    cubeComplexMap he he' hβ lo' so' shift ≫
        (cubeComplexConeIso he' lo' lo hlo hlast so' so shift).hom
      = (cubeComplexConeIso he lo' lo hlo hlast so' so shift).hom ≫
        (mappingCone.map (cubeFaceMap he lo so shift) (cubeFaceMap he' lo so shift)
          (cubeComplexMap (he.face false) (he'.face false) (hβ.face false) lo so shift)
          (cubeComplexMap (he.face true) (he'.face true) (hβ.face true) lo so shift)
          (cubeFaceMap_comp_cubeComplexMap he he' hβ lo so shift))⟦(-1 : ℤ)⟧' :=
  mappingCone.splitIso_hom_naturality (cubeSplitting he lo' lo hlo hlast so' so shift)
    (cubeSplitting he' lo' lo hlo hlast so' so shift) _ _ _ _
    (fun j => cubeObjMap_comp_cubeFaceProj β false so' so shift j j
      (fun s hs => (cubeSnoc_false_mem_cubeLayer s shift j).1 hs))
    (fun j c h => cubeObjMap_comp_cubeFaceProj β true so' so shift j c
      (fun s hs => (cubeSnoc_true_mem_cubeLayer s shift h).1 hs))

end BarNatan

import Canon.Lemmas.Algebra.SimplicialModules.Cotensor
import Canon.Lemmas.Algebra.SimplicialModules.FamilySum
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex

/-!
# The total complex of the cotensors with all simplices

For a complex `K` of simplicial modules the cotensors `K ^ Δ[q]` form a simplicial object in `q`.
Its total complex has in degree `n` the sum of the cotensors of `K m` with `Δ[q]`, `q + m = n`,
and receives `K` by the constants at `q = 0`.

## Main definitions

* `SimplicialDifferential.cotensorTotal A`: the total complex, as a functor.
* `SimplicialDifferential.toCotensorTotal A`: the map from the identity.
-/

universe u

open CategoryTheory Opposite Simplicial

namespace SimplicialDifferential

variable {A : SimplicialObject CommRingCat.{u}}

/-- The cotensors of a simplicial module with all simplices. -/
noncomputable def cotensorSimplicial
    (M : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) :
    SimplicialObject (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) where
  obj q := cotensorObj M q.unop
  map θ := (cotensorPre θ.unop).app M
  map_id q := congrArg (fun η => NatTrans.app η M) (cotensorPre_id q.unop)
  map_comp θ η := congrArg (fun ζ => NatTrans.app ζ M) (cotensorPre_comp θ.unop η.unop)

/-- A map on the cotensors with all simplices. -/
noncomputable def cotensorSimplicialMap
    {M N : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)} (g : M ⟶ N) :
    cotensorSimplicial M ⟶ cotensorSimplicial N where
  app q := cotensorMap g q.unop
  naturality _ _ θ := ((cotensorPre θ.unop).naturality g).symm

/-- The alternating sum of the precompositions with the faces. -/
noncomputable abbrev cotensorFace
    (M : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) (q : ℕ) :
    cotensorObj M ⦋q + 1⦌ ⟶ cotensorObj M ⦋q⦌ :=
  AlgebraicTopology.AlternatingFaceMapComplex.objD (cotensorSimplicial M) q

theorem cotensorFace_comp_cotensorFace
    (M : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) (q : ℕ) :
    cotensorFace M (q + 1) ≫ cotensorFace M q = 0 :=
  AlgebraicTopology.AlternatingFaceMapComplex.d_squared (cotensorSimplicial M) q

@[reassoc]
theorem cotensorFace_naturality {M N : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)}
    (g : M ⟶ N) (q : ℕ) :
    cotensorFace M q ≫ cotensorMap g ⦋q⦌ = cotensorMap g ⦋q + 1⦌ ≫ cotensorFace N q := by
  have h := ((AlgebraicTopology.alternatingFaceMapComplex _).map
    (cotensorSimplicialMap g)).comm (q + 1) q
  rw [AlgebraicTopology.alternatingFaceMapComplex_obj_d,
    AlgebraicTopology.alternatingFaceMapComplex_obj_d] at h
  exact h.symm

/-- The bidegrees of a degree of the total complex. -/
abbrev Bidegree (n : ℤ) : Type u :=
  ULift.{u} {j : ℕ × ℤ // (j.1 : ℤ) + j.2 = n}

variable (K : ModuleComplex A)

/-- The term of a bidegree. -/
noncomputable abbrev bidegreeTerm (n : ℤ) (j : Bidegree.{u} n) :
    PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat) :=
  cotensorObj (K.X j.down.1.2) ⦋j.down.1.1⦌

/-- A degree of the total complex. -/
noncomputable abbrev totalTerm (n : ℤ) :
    PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat) :=
  PresheafOfModules.familySum (bidegreeTerm K n)

/-- The inclusion of a bidegree. -/
noncomputable def bidegreeInclusion (q : ℕ) (m n : ℤ) (h : (q : ℤ) + m = n) :
    cotensorObj (K.X m) ⦋q⦌ ⟶ totalTerm K n :=
  PresheafOfModules.familyInclusion (bidegreeTerm K n) ⟨⟨(q, m), h⟩⟩

/-- The part of the differential given by the faces. -/
noncomputable def facePart : ∀ (q : ℕ) (m n : ℤ), (q : ℤ) + m = n + 1 →
    (cotensorObj (K.X m) ⦋q⦌ ⟶ totalTerm K n)
  | 0, _, _, _ => 0
  | q + 1, m, n, h => cotensorFace (K.X m) q ≫ bidegreeInclusion K q m n (by push_cast at h; omega)

theorem facePart_succ (q : ℕ) (m n : ℤ) (h : ((q + 1 : ℕ) : ℤ) + m = n + 1) :
    facePart K (q + 1) m n h =
      cotensorFace (K.X m) q ≫ bidegreeInclusion K q m n (by push_cast at h; omega) :=
  rfl

/-- The differential on a bidegree. -/
noncomputable def bidegreeDifferential (q : ℕ) (m n : ℤ) (h : (q : ℤ) + m = n + 1) :
    cotensorObj (K.X m) ⦋q⦌ ⟶ totalTerm K n :=
  ((-1 : ℤ) ^ q) • (cotensorMap (K.d m (m - 1)) ⦋q⦌ ≫
    bidegreeInclusion K q (m - 1) n (by omega)) + facePart K q m n h

/-- The differential of the total complex. -/
noncomputable def totalTermDifferential (i j : ℤ) : totalTerm K i ⟶ totalTerm K j :=
  if h : j + 1 = i then PresheafOfModules.familyDesc fun x =>
    bidegreeDifferential K x.down.1.1 x.down.1.2 j (x.down.2.trans h.symm)
  else 0

/-- The differential on the inclusion of a bidegree. -/
theorem bidegreeInclusion_differential (q : ℕ) (m i j : ℤ) (h : (q : ℤ) + m = i) (hij : j + 1 = i) :
    bidegreeInclusion K q m i h ≫ totalTermDifferential K i j =
      bidegreeDifferential K q m j (h.trans hij.symm) := by
  rw [totalTermDifferential, dif_pos hij]
  exact PresheafOfModules.familyInclusion_desc (M := bidegreeTerm K i) _ ⟨⟨(q, m), h⟩⟩

/-- The differential has square zero on a bidegree. -/
theorem bidegreeDifferential_comp (q : ℕ) (m i j : ℤ) (h : (q : ℤ) + m = i + 1)
    (hij : j + 1 = i) :
    bidegreeDifferential K q m i h ≫ totalTermDifferential K i j = 0 := by
  have hdd : ∀ (m₁ m₂ m₃ : ℤ) (q : ℕ), cotensorMap (K.d m₁ m₂) ⦋q⦌ ≫
      cotensorMap (K.d m₂ m₃) ⦋q⦌ = 0 := fun m₁ m₂ m₃ q => by
    refine ((cotensor ⦋q⦌).map_comp _ _).symm.trans ?_
    rw [K.d_comp_d]
    exact (cotensor ⦋q⦌).map_zero _ _
  rw [bidegreeDifferential, Preadditive.add_comp, Preadditive.zsmul_comp, Category.assoc,
    bidegreeInclusion_differential K q (m - 1) i j _ hij, bidegreeDifferential]
  cases q with
  | zero =>
    simp only [facePart, add_zero, Limits.zero_comp, pow_zero, one_smul]
    rw [reassoc_of% hdd, Limits.zero_comp]
  | succ q =>
    rw [facePart_succ, facePart_succ, Category.assoc,
      bidegreeInclusion_differential K q m i j _ hij, bidegreeDifferential, Preadditive.comp_add,
      Preadditive.comp_add, Preadditive.comp_zsmul, Preadditive.comp_zsmul, reassoc_of% hdd,
      Limits.zero_comp, smul_zero, zero_add, cotensorFace_naturality_assoc, pow_succ, mul_neg_one,
      neg_smul, ← add_assoc, neg_add_cancel, zero_add]
    cases q with
    | zero => exact Limits.comp_zero
    | succ q => rw [facePart_succ, ← Category.assoc, cotensorFace_comp_cotensorFace,
        Limits.zero_comp]

/-- The total complex of the cotensors. -/
noncomputable def cotensorTotalObj : ModuleComplex A where
  X := totalTerm K
  d := totalTermDifferential K
  shape _ _ h := dif_neg h
  d_comp_d' i j k (hij : j + 1 = i) (hjk : k + 1 = j) :=
    PresheafOfModules.familySum_hom_ext fun x => by
      rw [Limits.comp_zero, ← Category.assoc]
      refine (congrArg (· ≫ totalTermDifferential K j k)
        (bidegreeInclusion_differential K x.down.1.1 x.down.1.2 i j x.down.2 hij)).trans ?_
      exact bidegreeDifferential_comp K _ _ j k _ hjk

variable {K} {L M : ModuleComplex A}

/-- A map on a degree of the total complexes. -/
noncomputable def totalTermMap (f : K ⟶ L) (n : ℤ) : totalTerm K n ⟶ totalTerm L n :=
  PresheafOfModules.familyDesc fun x => cotensorMap (f.f x.down.1.2) ⦋x.down.1.1⦌ ≫
    bidegreeInclusion L x.down.1.1 x.down.1.2 n x.down.2

@[reassoc]
theorem bidegreeInclusion_map (f : K ⟶ L) (q : ℕ) (m n : ℤ) (h : (q : ℤ) + m = n) :
    bidegreeInclusion K q m n h ≫ totalTermMap f n =
      cotensorMap (f.f m) ⦋q⦌ ≫ bidegreeInclusion L q m n h :=
  PresheafOfModules.familyInclusion_desc (M := bidegreeTerm K n) _ ⟨⟨(q, m), h⟩⟩

theorem totalTermMap_comm (f : K ⟶ L) (i j : ℤ) (hij : j + 1 = i) :
    totalTermMap f i ≫ totalTermDifferential L i j =
      totalTermDifferential K i j ≫ totalTermMap f j := by
  refine PresheafOfModules.familySum_hom_ext fun ⟨⟨(q, m), h⟩⟩ => ?_
  change bidegreeInclusion K q m i h ≫ _ = bidegreeInclusion K q m i h ≫ _
  rw [bidegreeInclusion_map_assoc, bidegreeInclusion_differential L q m i j h hij,
    ← Category.assoc, bidegreeInclusion_differential K q m i j h hij, bidegreeDifferential,
    bidegreeDifferential, Preadditive.comp_add, Preadditive.add_comp, Preadditive.comp_zsmul,
    Preadditive.zsmul_comp, Category.assoc, bidegreeInclusion_map, ← Category.assoc,
    ← Category.assoc]
  refine congrArg₂ (· + ·) (congrArg (fun φ => ((-1 : ℤ) ^ q) • (φ ≫ _)) ?_) ?_
  · exact (((cotensor ⦋q⦌).map_comp _ _).symm.trans ((congrArg (cotensor ⦋q⦌).map
      (f.comm m (m - 1))).trans ((cotensor ⦋q⦌).map_comp _ _)))
  · cases q with
    | zero => simp [facePart]
    | succ q =>
      rw [facePart_succ, facePart_succ, Category.assoc, bidegreeInclusion_map,
        cotensorFace_naturality_assoc]

variable (A) in
/-- **The total complex of the cotensors with all simplices.** -/
noncomputable def cotensorTotal : ModuleComplex A ⥤ ModuleComplex A where
  obj := cotensorTotalObj
  map f :=
    { f := totalTermMap f
      comm' := fun i j h => totalTermMap_comm f i j h }
  map_id K := HomologicalComplex.hom_ext _ _ fun n =>
    PresheafOfModules.familySum_hom_ext fun ⟨⟨(q, m), h⟩⟩ => by
      refine (bidegreeInclusion_map (𝟙 K) q m n h).trans ?_
      exact ((congrArg (· ≫ _) ((cotensor ⦋q⦌).map_id _)).trans (Category.id_comp _)).trans
        (Category.comp_id _).symm
  map_comp f g := HomologicalComplex.hom_ext _ _ fun n =>
    PresheafOfModules.familySum_hom_ext fun ⟨⟨(q, m), h⟩⟩ => by
      refine (bidegreeInclusion_map (f ≫ g) q m n h).trans ?_
      change _ = bidegreeInclusion _ q m n h ≫ totalTermMap f n ≫ totalTermMap g n
      rw [bidegreeInclusion_map_assoc, bidegreeInclusion_map, ← Category.assoc]
      exact congrArg (· ≫ _) ((cotensor ⦋q⦌).map_comp _ _)

variable (K) in
/-- The constants at the simplex `Δ[0]`, in the total complex. -/
noncomputable def toCotensorTotalApp : K ⟶ cotensorTotalObj K where
  f n := constantsApp (K.X n) ⦋0⦌ ≫ bidegreeInclusion K 0 n n (by simp)
  comm' i j (h : j + 1 = i) := by
    change (constantsApp (K.X i) ⦋0⦌ ≫ bidegreeInclusion K 0 i i _) ≫
      totalTermDifferential K i j = K.d i j ≫ constantsApp (K.X j) ⦋0⦌ ≫ _
    rw [Category.assoc, bidegreeInclusion_differential K 0 i i j _ h]
    obtain rfl : j = i - 1 := by omega
    rw [bidegreeDifferential]
    simp only [facePart, add_zero, pow_zero, one_smul]
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) ((constants ⦋0⦌).naturality (K.d i (i - 1))).symm

variable (A) in
/-- The map from a complex to the total complex of its cotensors. -/
noncomputable def toCotensorTotal : 𝟭 (ModuleComplex A) ⟶ cotensorTotal A where
  app := toCotensorTotalApp
  naturality K L f := HomologicalComplex.hom_ext _ _ fun n => by
    change f.f n ≫ constantsApp (L.X n) ⦋0⦌ ≫ bidegreeInclusion L 0 n n _ =
      (constantsApp (K.X n) ⦋0⦌ ≫ bidegreeInclusion K 0 n n _) ≫ totalTermMap f n
    rw [Category.assoc, bidegreeInclusion_map, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) ((constants ⦋0⦌).naturality (f.f n))

end SimplicialDifferential

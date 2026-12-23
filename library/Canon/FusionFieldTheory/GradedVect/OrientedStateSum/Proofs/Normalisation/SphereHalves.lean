/-
The two halves of a sphere of one colour as values of an oriented theory at the two discs.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.LineCells
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.BirthHalf
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.DiscSplit
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.InsertInterval
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.SphereVertex
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.ConstantColour
import Canon.Lemmas.FusionFieldTheory.Closed.AvoidingCells

/-!
# The halves of the cut sphere

The sphere of the plane has an interval in the middle of its second direction, as its tangent
planes map onto that direction away from the poles.  Cut there it is, under any signs positive at
the frames of the pair, the sphere with its cut.  So, painted with one colour, it is a cell of
length two with unit faces whose short faces have, in a theory of a family of fixed points, the
values of one oriented theory at the disc and at the reflected disc.  The same values does every
planar theory have at the uncoloured cell which is read, through the signs of the frames, as an
oriented theory.

## Main results

* `FusionFieldTheory.Normalisation.exists_cutSphere`: the sphere of the plane with its cut.
* `FusionFieldTheory.Normalisation.exists_sphereHalves`: **the halves of the sphere of one colour.**
-/

open Bundle Module Set Function Simplicial HigherBord CategoryTheory Opposite
open HigherCat hiding cellIndex mapSpace
open Canon.Bordism (StructuredFamily fieldStructure structureClassType)
open CobordismLow.DimensionTwo.DualPart (cellIndex)
open CobordismGeneral.Values
open scoped Manifold ContDiff MonoidalCategory

noncomputable section

namespace FusionFieldTheory.Normalisation

open Extension (Signs sphereTriangle sphereMember lowerMember upperMember)
open CobordismLow (mapPoint isAdmissible_mapPoint strToFields strToFieldBord)
open CobordismLow.Opens (fieldBord fieldBordMap value)
open FusionFieldTheory.CircleValue (cellMap)
open HigherCat.NUpleSimplicialSpace (loopIndex loopIndexMap)
open CosliceTwo (lineLevel lineHom lengthCells)
open Stabilise (paint)

/-- Space has dimension three. -/
local instance fact_finrank_sphereHalves (n : ℕ) :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

section Families

open Canon Canon.Bordism

/-- Families with fields on the same intervals agree if they agree after a change of intervals
which keeps the first and the last ones. -/
theorem eq_of_reindex_eq {n m : ℕ} {k k' : Fin n → ℕ} {a : SimplexCategory} {D : FieldType n}
    {x y : StructuredFamily (fieldStructure D) m k a}
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (h₀ : ∀ i, g i 0 = 0)
    (h₁ : ∀ i, g i (Fin.last (k' i)) = Fin.last (k i))
    (hI : x.family.intervals = y.family.intervals)
    (h : x.reindex some g (𝟙 a) = y.reindex some g (𝟙 a)) : x = y := by
  have hbox : ∀ (z : StructuredFamily (fieldStructure D) m k a) {β} {p : Point n a.len},
      p ∈ z.family.part β → p ∈ (z.reindex some g (𝟙 a)).family.part β := fun z β p hp => by
    refine (BordismFamily.mem_reindex_part _ g (𝟙 a)).2 ⟨fun i => ?_, ?_⟩
    · have hb := (z.family.isBordismFamily β).mem_box p hp i
      simpa [IntervalGrid.reindex, IntervalFamily.reindex, h₀, h₁,
        TopologicalSimplex.map_id] using hb
    · simpa [TopologicalSimplex.map_id] using hp
  have hback : ∀ (z : StructuredFamily (fieldStructure D) m k a) {β} {p : Point n a.len},
      p ∈ (z.reindex some g (𝟙 a)).family.part β → p ∈ z.family.part β := fun z β p hp => by
    simpa [TopologicalSimplex.map_id] using
      ((BordismFamily.mem_reindex_part _ g (𝟙 a)).1 hp).2
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext hI (funext fun β => Set.ext fun p =>
    ⟨fun hp => hback y (h ▸ hbox x hp), fun hp => hback x (h.symm ▸ hbox y hp)⟩)) fun p hp hp' => ?_
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
  obtain ⟨γ, hγ⟩ := mem_iUnion.1 hp'
  have key := StructuredFamily.value_congr h (p := p) (mem_iUnion.2 ⟨β, hbox x hβ⟩)
    (mem_iUnion.2 ⟨γ, hbox y hγ⟩)
  have e : ∀ (z : StructuredFamily (fieldStructure D) m k a)
      (q : (z.reindex some g (𝟙 a)).family.total) (hq : q.1 ∈ z.family.total),
      value (z.reindex some g (𝟙 a)) q = value z ⟨q.1, hq⟩ := fun z q hq => by
    refine congrArg (value z) (Subtype.ext ?_)
    exact Prod.ext rfl (by simp [IsOpenPullback.toBase, TopologicalSimplex.map_id])
  exact (e x ⟨p, mem_iUnion.2 ⟨β, hbox x hβ⟩⟩ hp).symm.trans
    (key.trans (e y ⟨p, mem_iUnion.2 ⟨γ, hbox y hγ⟩⟩ hp'))

end Families

/-- The faces of the cut cell as maps of indices. -/
abbrev faceMap (j : Fin 3) : cellIndex 1 1 ⟶ cellIndex 1 2 :=
  (cellIndexFunctor 1 2).map (X := (⦋1⦌, ⦋1⦌)) (Y := (⦋1⦌, ⦋2⦌)) (𝟙 ⦋1⦌, SimplexCategory.δ j)

/-- The intervals of the sphere with its cut, as smooth families. -/
def triangleIntervals (i : Fin 2) : IntSimplex (cellIndex 1 2 i).len 0 where
  a j _ := ((sphereTriangle : StructuredFamily _ _ _ _).family.intervals i).lo j default
  b j _ := ((sphereTriangle : StructuredFamily _ _ _ _).family.intervals i).hi j default
  smooth_a _ := ExtSimplex.isSmooth_const _
  smooth_b _ := ExtSimplex.isSmooth_const _
  lt j _ := ((sphereTriangle : StructuredFamily _ _ _ _).family.intervals i).lo_lt_hi j default
  a_mono _ _ h _ :=
    ((sphereTriangle : StructuredFamily _ _ _ _).family.intervals i).monotone_lo default h
  b_mono _ _ h _ :=
    ((sphereTriangle : StructuredFamily _ _ _ _).family.intervals i).monotone_hi default h

/-- The middle interval of the cut lies strictly between the poles. -/
theorem triangleIntervals_middle {x : ℝ}
    (ha : (triangleIntervals 1).a 1 (ExtSimplex.vertex 0) ≤ x)
    (hb : x ≤ (triangleIntervals 1).b 1 (ExtSimplex.vertex 0)) : x ^ 2 < 1 := by
  change 1 - 4 + ((1 : ℕ) : ℝ) * (3 - 1 / 2) ≤ x at ha
  change x ≤ -2 + ((1 : ℕ) : ℝ) * (3 - 1 / 2) at hb
  norm_num at ha hb
  nlinarith

/-- Away from the poles the tangent planes of the sphere map onto its last time. -/
theorem exists_mfderiv_sphereEmbedding_snd
    (x : (BordismB.ClosedOrientedManifold.sphere 2).carrier)
    (hx : (sphereEmbedding x).2 1 ^ 2 < 1) (c : ℝ) :
    ∃ u, (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) sphereEmbedding x u).2 1 = c := by
  have h2 : (sphereEmbedding x).2 1 = spherePoint x 2 := by
    rw [sphereEmbedding, sphereShear_apply]; rfl
  rw [h2] at hx
  have hv : inner ℝ (spherePoint x) (spherePoint x) = (1 : ℝ) := by
    rw [PiLp.inner_apply, ← spherePoint_dotProduct x]
    exact Finset.sum_congr rfl fun j _ => by simp [sq]
  let w : EuclideanSpace ℝ (Fin 3) :=
    (c / (1 - spherePoint x 2 ^ 2)) •
      (EuclideanSpace.single 2 1 - spherePoint x 2 • spherePoint x)
  have hw : w ∈ (ℝ ∙ spherePoint x)ᗮ := by
    refine Submodule.smul_mem _ _ (Submodule.mem_orthogonal_singleton_iff_inner_right.2 ?_)
    rw [inner_sub_right, inner_smul_right, hv, EuclideanSpace.inner_single_right]
    simp
  have hr := range_mvfderiv_subtypeVal (n := 2) (E := EuclideanSpace ℝ (Fin (2 + 1)))
    (show Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 from x)
  obtain ⟨u, hu⟩ := hr.ge hw
  refine ⟨u, ?_⟩
  refine (congrArg (fun z => z.2 1) (mfderiv_sphereEmbedding x u)).trans ?_
  refine (congrArg (fun z => (sphereShear z).2 1) hu).trans ?_
  rw [sphereShear_apply]
  change w 2 = c
  have hne : 1 - spherePoint x 2 ^ 2 ≠ 0 := by linarith
  simp only [w, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, PiLp.single_apply]
  field_simp
  simp

section Cut

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]

/-- The fields of classes at the signs are natural in the indices. -/
theorem mapPoint_map_app (c : C(OrthonormalFrameB 2 E, Signs 2))
    (hc : ∀ (g : Matrix.orthogonalGroup (Fin 2) ℝ) b, c (g • b) = g • c b)
    {K K' : Fin 2 → SimplexCategory} (f : K' ⟶ K)
    (q : (((planar E).obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    (((strToFieldBord E ≫ fieldBordMap (mapPoint c hc) (isAdmissible_mapPoint c hc)).app
        (((1 : ℕ), op K') : SegalGamma × _)).app (op ⦋0⦌)
          ((((planar E).obj (1 : ℕ)).map f.op).app (op ⦋0⦌) q)) =
      ((fieldBord (structureClassType 2 (Signs 2))).map
        (CobordismLow.Local.vertexIndex 1 f)).app (op ⦋0⦌)
          (((strToFieldBord E ≫ fieldBordMap (mapPoint c hc) (isAdmissible_mapPoint c hc)).app
            (((1 : ℕ), op K) : SegalGamma × _)).app (op ⦋0⦌) q) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    ((strToFieldBord E ≫ fieldBordMap (mapPoint c hc) (isAdmissible_mapPoint c hc)).naturality
      ((𝟙 _, f.op) : (((1 : ℕ), op K) : SegalGamma × (Fin 2 → SimplexCategory)ᵒᵖ) ⟶
        ((1 : ℕ), op K'))) (op ⦋0⦌)) q
  refine Eq.trans ?_ h
  refine congrArg _ ?_
  simp [Functor.uncurry_obj_map]
  rfl

variable {Q : Type} [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 2) Q]
  {pr : Q → X}
  {φ : Q → OrthonormalFrameB 2 E}

/-- **The sphere of the plane with its cut.** -/
theorem exists_cutSphere
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 2 :
      Matrix.rotationGroup 2 →* Matrix.orthogonalGroup (Fin 2) ℝ) pr φ) :
    ∃ (p : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (n := 0) (zeroIndex 0)))) _⦋0⦌)
      (g : (BordismB.ClosedOrientedManifold.sphere 2).carrier → X)
      (A : ∀ x, ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E (g x))
      (q : (((planar E).obj (1 : ℕ)).obj (op (cellIndex 1 2))) _⦋0⦌),
      (∀ x i, (p.1.1 i).b 0 (ExtSimplex.vertex 0) < (sphereEmbedding x).2 i ∧
        (sphereEmbedding x).2 i < (p.1.1 i).a (Fin.last _) (ExtSimplex.vertex 0)) ∧
      GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p.1.2 0) = range (fun x =>
        Total.toInf ((sphereEmbedding x).1, (sphereEmbedding x).2,
          ExtSimplex.vertex (0 : Fin 1))) ∧
      Continuous g ∧
      Continuous (fun z : (BordismB.ClosedOrientedManifold.sphere 2).carrier ×
          ((Fin 2 → ℝ) × (Fin 2 → ℝ)) =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (g z.1) (A z.1 z.2)) ∧
      (∀ x (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) x)),
        b.orientation = (BordismB.ClosedOrientedManifold.sphere 2).orientation.toFun x →
        ∃ y : PositiveFrame φ, ∀ i, (⟨g x, A x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ))
          sphereEmbedding x (b (Fin.cast finrank_euclideanSpace_fin.symm i)))⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin 2)) E) = ⟨y.proj, y.vec i⟩) ∧
      (∀ x v, ((Total.toInf ((sphereEmbedding x).1, (sphereEmbedding x).2,
          ExtSimplex.vertex (0 : Fin 1)),
          extendZeroProd 2 2 (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) sphereEmbedding x v)),
        (⟨g x, A x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) sphereEmbedding x v)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 2)) E)) ∈ p.1.2 0) ∧
      AvoidsIntervals (k := 1) (m := 1) (K := lineLevel ⦋2⦌)
        ((((planar E).obj (1 : ℕ)).map (Bridge.cellPlaceHom (n := 0) ⦋1⦌ ⦋2⦌).op).app
          (op ⦋0⦌) q) ∧
      (((planar E).obj (1 : ℕ)).map
          (loopIndexMap 1 (n := 1) (lineHom (SimplexCategory.δ (1 : Fin 3)))).op).app (op ⦋0⦌)
          ((((planar E).obj (1 : ℕ)).map (Bridge.cellPlaceHom (n := 0) ⦋1⦌ ⦋2⦌).op).app
            (op ⦋0⦌) q) = p ∧
      ∀ (c : C(OrthonormalFrameB 2 E, Signs 2))
        (hc : ∀ (g : Matrix.orthogonalGroup (Fin 2) ℝ) b, c (g • b) = g • c b),
        (∀ u, c (φ u) = QuotientGroup.mk 1) →
        (((strToFieldBord E ≫ fieldBordMap (mapPoint c hc) (isAdmissible_mapPoint c hc)).app
            (((1 : ℕ), op (cellIndex 1 1)) : SegalGamma × _)).app (op ⦋0⦌)
              ((((planar E).obj (1 : ℕ)).map (faceMap 2).op).app (op ⦋0⦌) q) :) =
          Extension.lowerMember ∧
        (((strToFieldBord E ≫ fieldBordMap (mapPoint c hc) (isAdmissible_mapPoint c hc)).app
            (((1 : ℕ), op (cellIndex 1 1)) : SegalGamma × _)).app (op ⦋0⦌)
              ((((planar E).obj (1 : ℕ)).map (faceMap 0).op).app (op ⦋0⦌) q) :) =
          Extension.upperMember := by
  obtain ⟨pc, g, A, hI, hsupp, hg, hAc, hpos, hA, hclass⟩ := exists_sphereTuple hφ
    (k := fun i : Fin 2 => (cellIndex 1 1 i).len)
    (funext fun i => by fin_cases i <;> rfl) memberIntervals sphereEmbedding_mem_gap
  -- the middle interval
  obtain ⟨t, ht, htp⟩ := exists_reindex_eq (k := fun i : Fin 2 => (cellIndex 1 2 i).len) pc
    triangleIntervals (fun i => (faceMap 1 i).toOrderHom)
    (by
      rw [hI]
      funext i
      refine IntSimplex.ext (funext₂ fun j s => ?_) (funext₂ fun j s => ?_) <;>
        · fin_cases i <;> fin_cases j <;> rfl)
    (by
      rw [hI]
      ext x
      refine forall_congr' fun i => ?_
      fin_cases i <;> rfl)
    (fun β i j x hx ha hb => by
      obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
      rw [hsupp] at hx
      obtain ⟨x, rfl⟩ := hx
      rw [hI]
      fin_cases i
      · fin_cases j
        · exact Or.inl ⟨0, ha, hb⟩
        · exact Or.inl ⟨1, ha, hb⟩
      · fin_cases j
        · exact Or.inl ⟨0, ha, hb⟩
        · refine Or.inr fun v => ?_
          obtain ⟨u, hu⟩ := exists_mfderiv_sphereEmbedding_snd x
            (triangleIntervals_middle ha hb) (v 1)
          refine ⟨_, hA x u, rfl, fun i' hi' => ?_⟩
          obtain rfl : i' = 1 := le_antisymm (Fin.le_last i') hi'
          exact hu
        · exact Or.inl ⟨1, ha, hb⟩)
  let t' : (((planar E).obj (1 : ℕ)).obj (op (cellIndex 1 2))) _⦋0⦌ := t
  have htf : (((planar E).obj (1 : ℕ)).map (faceMap 1).op).app (op ⦋0⦌) t' = pc := htp
  have hplace : ((Bridge.cellPlaceHom (n := 0) ⦋1⦌ ⦋1⦌) :
      loopIndex 2 (n := 0) (zeroIndex 0) ⟶ cellIndex 1 1) =
      eqToHom (funext fun i => by fin_cases i <;> rfl) :=
    funext fun i => by rw [CategoryTheory.Functor.eqToHom_proj]; fin_cases i <;> rfl
  have hp : (((planar E).obj (1 : ℕ)).map
        (loopIndexMap 1 (n := 1) (lineHom (SimplexCategory.δ (1 : Fin 3)))).op).app (op ⦋0⦌)
        ((((planar E).obj (1 : ℕ)).map (Bridge.cellPlaceHom (n := 0) ⦋1⦌ ⦋2⦌).op).app
          (op ⦋0⦌) t') =
      (((planar E).obj (1 : ℕ)).map (Bridge.cellPlaceHom (n := 0) ⦋1⦌ ⦋1⦌).op).app (op ⦋0⦌) pc := by
    have e := congrArg (fun f => (((planar E).obj (1 : ℕ)).map (Quiver.Hom.op f)).app (op ⦋0⦌) t')
      (Bridge.cellPlaceHom_naturality (n := 0) (𝟙 ⦋1⦌) (SimplexCategory.δ (1 : Fin 3)))
    simp only [op_comp, Functor.map_comp, NatTrans.comp_app_apply] at e
    exact e.trans (congrArg _ htf)
  have key : ∀ (K : Fin 2 → SimplexCategory) (e : K = cellIndex 1 1),
      let p := (((planar E).obj (1 : ℕ)).map (eqToHom e).op).app (op ⦋0⦌) pc
      (∀ x i, (p.1.1 i).b 0 (ExtSimplex.vertex 0) < (sphereEmbedding x).2 i ∧
        (sphereEmbedding x).2 i < (p.1.1 i).a (Fin.last _) (ExtSimplex.vertex 0)) ∧
      GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p.1.2 0) = range (fun x =>
        Total.toInf ((sphereEmbedding x).1, (sphereEmbedding x).2,
          ExtSimplex.vertex (0 : Fin 1))) ∧
      ∀ x v, ((Total.toInf ((sphereEmbedding x).1, (sphereEmbedding x).2,
          ExtSimplex.vertex (0 : Fin 1)),
          extendZeroProd 2 2 (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) sphereEmbedding x v)),
        (⟨g x, A x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) sphereEmbedding x v)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 2)) E)) ∈ p.1.2 0 := by
    rintro K rfl
    simp only [eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
    exact ⟨hI ▸ sphereEmbedding_mem_gap, hsupp, hA⟩
  obtain ⟨hb, hs, hm⟩ := key (loopIndex 2 (n := 0) (zeroIndex 0))
    (funext fun i => by fin_cases i <;> rfl)
  refine ⟨_, g, A, t', ?_, ?_, hg, hAc, hpos, ?_, ?_, rfl, fun c hc hcq => ?_⟩
  · rw [hp, hplace]; exact hb
  · rw [hp, hplace]; exact hs
  · rw [hp, hplace]; exact hm
  · intro y hy i hi j
    obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 hi)
    obtain ⟨z, hz, rfl⟩ := hy
    have hz' : z.1.1 ∈ GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (t.1.2 0) := ⟨z, hz.1, rfl⟩
    rw [congrArg Prod.snd ht, hsupp] at hz'
    obtain ⟨x, hx⟩ := hz'
    obtain ⟨h0, h1⟩ := sphereEmbedding_mem_gap x 0
    have hI0 : t.1.1 = triangleIntervals := congrArg Prod.fst ht
    change (t.1.1 0).a _ _ ≥ _ ∨ (t.1.1 0).b _ _ ≤ _
    simp only
    rw [hI0, ← hx]
    fin_cases j
    · exact Or.inr h0.le
    · exact Or.inl h1.le
  · let Ψ := strToFieldBord E ≫ fieldBordMap (mapPoint c hc) (isAdmissible_mapPoint c hc)
    have hΨpc : (Ψ.app (((1 : ℕ), op (cellIndex 1 1)) : SegalGamma × _)).app (op ⦋0⦌) pc =
        sphereMember :=
      mapValue_eq_sphereMember c hc hcq hI hsupp hclass
    have hΨ : (Ψ.app (((1 : ℕ), op (cellIndex 1 2)) : SegalGamma × _)).app (op ⦋0⦌) t' =
        sphereTriangle := by
      refine eq_of_reindex_eq (fun i => (faceMap 1 i).toOrderHom)
        (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl) ?_ ?_
      · refine funext fun i => Canon.Bordism.IntervalFamily.ext (funext₂ fun j s => ?_)
          (funext₂ fun j s => ?_)
        · change (t.1.1 i).a j _ = _
          rw [congrFun (congrArg Prod.fst ht) i, Subsingleton.elim s default]
          rfl
        · change (t.1.1 i).b j _ = _
          rw [congrFun (congrArg Prod.fst ht) i, Subsingleton.elim s default]
          rfl
      · refine ((CobordismLow.Opens.fieldBord_map_apply (CobordismLow.Local.vertexIndex 1
          (faceMap 1)) _).symm.trans ((mapPoint_map_app c hc (faceMap 1) t').symm.trans
            ((congrArg _ htf).trans hΨpc))).trans ?_
        exact CobordismLow.Opens.fieldBord_map_apply
          (CobordismLow.Local.vertexIndex 1 (faceMap 1)) _
    exact ⟨(mapPoint_map_app c hc (faceMap 2) t').trans
        ((congrArg _ hΨ).trans Extension.map_sphereTriangle_two),
      (mapPoint_map_app c hc (faceMap 0) t').trans
        ((congrArg _ hΨ).trans Extension.map_sphereTriangle_zero)⟩

end Cut

section Halves

/-- A value read at an equal index is the value of the moved cell. -/
theorem map_evalAt_map_eqToHom {n : ℕ} {R A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (Z : (symmMonoidalFun R A).Obj) {K K' : Fin n → SimplexCategory} (e : K = K')
    {f : K' ⟶ K} (hf : f = eqToHom e.symm) {g : K ⟶ K'} (hg : g = eqToHom e)
    (x : ((R.obj (1 : ℕ)).obj (op K')) _⦋0⦌) :
    ((A.obj (1 : ℕ)).map f.op).app (op ⦋0⦌)
        ((symmMonoidalFun.evalAt A (op K) (((R.obj (1 : ℕ)).map g.op).app (op ⦋0⦌) x)).app
          (op ⦋0⦌) Z) =
      (symmMonoidalFun.evalAt A (op K') x).app (op ⦋0⦌) Z := by
  subst e hf hg
  simp

/-- The square of a disc is the value at the disc as a member of the cells. -/
theorem discValue_eq {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2))) (Functor.uncurry.obj C)) _⦋0⦌)
    (z : ((fieldBord (structureClassType 2 (Signs 2))).obj RotationSphere.discIndex) _⦋0⦌) :
    Handles.discValue W z =
      (coherentNat.evalAt (G := Functor.uncurry.obj C)
        (CobordismLow.Local.Index.mk 1 (cellIndex 1 1))
        (Extension.squareMember.app (op ⦋0⦌) z)).app (op ⦋0⦌) W := by
  have key : ∀ {d d' : CobordismLow.Local.Index 2} (e : d = d')
      (z : ((fieldBord (structureClassType 2 (Signs 2))).obj d) _⦋0⦌),
      ((Functor.uncurry.obj C).map (eqToHom e)).app (op ⦋0⦌)
          ((coherentNat.evalAt (G := Functor.uncurry.obj C) d z).app (op ⦋0⦌) W) =
        (coherentNat.evalAt (G := Functor.uncurry.obj C) d'
          (((fieldBord (structureClassType 2 (Signs 2))).map (eqToHom e)).app (op ⦋0⦌) z)).app
            (op ⦋0⦌) W := by
    rintro d _ rfl z
    simp
  exact key Extension.cubeCell_eq_cell z

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  {B : Type} [TopologicalSpace B]
  {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
  {Q : Type} [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 2) Q]
  [ContinuousSMul (Matrix.rotationGroup 2) Q] {pr : Q → X}
  {φ : Q → (orthonormalFrameBundle 2 E).TotalSpace}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] in
/-- Painting commutes with the changes of indices. -/
theorem map_paint (b : B) {K K' : Fin 2 → SimplexCategory} (f : K' ⟶ K)
    (p : (((planar E).obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    (((colouredPlanar E B).obj (1 : ℕ)).map f.op).app (op ⦋0⦌) (paint b p) =
      paint b ((((planar E).obj (1 : ℕ)).map f.op).app (op ⦋0⦌) p) :=
  StableStrTuple.reindex_colour (fun i => (f i).toOrderHom) p (fun _ => b)
    fun _ => continuousOn_const

/-- **The halves of the sphere of one colour.** The sphere of the plane painted with one colour
is the long face of a cell of length two with unit faces, whose short faces have, in a theory of
a family of fixed points, the values of one oriented theory at the two discs, and this theory
forgets to the member at every vertex.  The cell is painted
from a planar one, whose short faces have these values in every planar theory which agrees with an
oriented one through the signs of the frames. -/
theorem exists_sphereHalves [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    (hA : IsSymmetricMonoidalComplete A)
    (hψ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 2 :
      Matrix.rotationGroup 2 →* Matrix.orthogonalGroup (Fin 2) ℝ) pr φ)
    (W₀ : FiniteGauge.PrincipalBundleB G B) (hne : Nonempty W₀.TotalSpace)
    (hW : ∀ (i : ℕ) (w : W₀.TotalSpace), Subsingleton (HomotopyGroup.Pi i W₀.TotalSpace w))
    (b : B) :
    letI := colourAction (H := Matrix.rotationGroup 2) (Q := Q) B W₀
    letI := CobordismGeneral.StructureGroup.pullbackAction
      (isPrincipalBundle_prodMap B hψ.1 W₀ fun _ _ _ _ => rfl)
      ColourBase.toProd
    haveI := (isClassifyingReduction_colourFrame B hψ W₀ hne hW).1.continuousSMul
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 A (Matrix.rotationGroup.inclusion 2)
    ∀ (H : nerve (SingleObj G) ⟶ homotopyFixedPoints TwoDim.planeRotations
        (symmMonoidalFun (PBordFrGamma 2 2) A).core)
      (T : (symmMonoidalFun (colouredPlanar E B) A).Obj),
      PBordStrGamma.IsTheoryOfFixedPoint
          ((Matrix.rotationGroup.inclusion 2).comp (ContinuousMonoidHom.fst _ G))
          (colourBundle B E) (isClassifyingReduction_colourFrame B hψ W₀ hne hW) T
          (colouredFixedPoint H) →
      ∃ (p : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (n := 0) (zeroIndex 0)))) _⦋0⦌)
        (g : (BordismB.ClosedOrientedManifold.sphere 2).carrier → X)
        (A' : ∀ x, ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E (g x)),
        (∀ x i, (p.1.1 i).b 0 (ExtSimplex.vertex 0) < (sphereEmbedding x).2 i ∧
          (sphereEmbedding x).2 i < (p.1.1 i).a (Fin.last _) (ExtSimplex.vertex 0)) ∧
        GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p.1.2 0) = range (fun x =>
          Total.toInf ((sphereEmbedding x).1, (sphereEmbedding x).2,
            ExtSimplex.vertex (0 : Fin 1))) ∧
        Continuous g ∧
        Continuous (fun z : (BordismB.ClosedOrientedManifold.sphere 2).carrier ×
            ((Fin 2 → ℝ) × (Fin 2 → ℝ)) =>
          TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (g z.1) (A' z.1 z.2)) ∧
        (∀ x (v : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) x)),
          v.orientation = (BordismB.ClosedOrientedManifold.sphere 2).orientation.toFun x →
          ∃ y : PositiveFrame φ, ∀ i, (⟨g x, A' x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ))
            sphereEmbedding x (v (Fin.cast finrank_euclideanSpace_fin.symm i)))⟩ :
              TotalSpace (EuclideanSpace ℝ (Fin 2)) E) = ⟨y.proj, y.vec i⟩) ∧
        (∀ x v, ((Total.toInf ((sphereEmbedding x).1, (sphereEmbedding x).2,
            ExtSimplex.vertex (0 : Fin 1)),
            extendZeroProd 2 2
              (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) sphereEmbedding x v)),
          (⟨g x, A' x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) sphereEmbedding x v)⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin 2)) E)) ∈ p.1.2 0) ∧
        ∃ (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2)))
            (Functor.uncurry.obj A)) _⦋0⦌)
          (q : (lengthCells (colouredPlanar E B) ⦋2⦌) _⦋0⦌),
          closedCells.HasUnitFaces 1 (n := 1) (colouredPlanar E B)
              (lineLevel ⦋2⦌) q ∧
          (((colouredPlanar E B).obj (1 : ℕ)).map
              (loopIndexMap 1 (n := 1) (lineHom (SimplexCategory.δ (1 : Fin 3)))).op).app (op ⦋0⦌)
              q = paint b p ∧
          SSet.π₀.mk (((Dualizable.placeInv (A.obj (1 : ℕ)) (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)
              ((symmMonoidalFun.evalAt A (op (loopIndex 1 (n := 1) (lineLevel ⦋1⦌)))
                ((((colouredPlanar E B).obj (1 : ℕ)).map
                  (loopIndexMap 1 (n := 1) (lineHom (SimplexCategory.δ (2 : Fin 3)))).op).app
                    (op ⦋0⦌) q)).app (op ⦋0⦌) T)) =
            SSet.π₀.mk (Handles.discValue W orientedDisc) ∧
          SSet.π₀.mk (((Dualizable.placeInv (A.obj (1 : ℕ)) (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)
              ((symmMonoidalFun.evalAt A (op (loopIndex 1 (n := 1) (lineLevel ⦋1⦌)))
                ((((colouredPlanar E B).obj (1 : ℕ)).map
                  (loopIndexMap 1 (n := 1) (lineHom (SimplexCategory.δ (0 : Fin 3)))).op).app
                    (op ⦋0⦌) q)).app (op ⦋0⦌) T)) =
            SSet.π₀.mk (Handles.discValue W reversedDisc) ∧
          (∀ v, SSet.π₀.mk ((TwoDim.fromFieldModel A).app (op ⦋0⦌)
              ((coherentNat.precomp (Extension.frameAt (QuotientGroup.mk 1 : Signs 2)) _).app
                (op ⦋0⦌) W)) =
            SSet.π₀.mk ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) (H.app (op ⦋0⦌) v))) ∧
          ∃ q₀ : (lengthCells (planar E) ⦋2⦌) _⦋0⦌, q = paint b q₀ ∧
            ∀ {A₁ : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2},
              (∀ d, SSet.KanComplex ((Functor.uncurry.obj A₁).obj d)) →
            ∀ (S : (symmMonoidalFun (planar E) A₁).Obj)
              (W₁ : (coherentNat (fieldBord (structureClassType 2 (Signs 2)))
                (Functor.uncurry.obj A₁)) _⦋0⦌)
              (c : C(OrthonormalFrameB 2 E, Signs 2))
              (hc : ∀ (g : Matrix.orthogonalGroup (Fin 2) ℝ) f, c (g • f) = g • c f),
              (∀ u, c (φ u) = QuotientGroup.mk 1) →
              (∀ (K : (Fin 2 → SimplexCategory)ᵒᵖ) (x : (((planar E).obj (1 : ℕ)).obj K) _⦋0⦌),
                SSet.π₀.mk ((symmMonoidalFun.evalAt A₁ K x).app (op ⦋0⦌) S) =
                  SSet.π₀.mk ((coherentNat.evalAt (((1 : ℕ), K) : SegalGamma × _)
                    (((strToFieldBord E ≫
                      fieldBordMap (mapPoint c hc) (isAdmissible_mapPoint c hc)).app
                        (((1 : ℕ), K) : SegalGamma × _)).app (op ⦋0⦌) x)).app (op ⦋0⦌) W₁)) →
              SSet.π₀.mk (((Dualizable.placeInv (A₁.obj (1 : ℕ)) (op ⦋1⦌)).app (op ⦋1⦌)).app
                  (op ⦋0⦌) ((symmMonoidalFun.evalAt A₁ (op (loopIndex 1 (n := 1) (lineLevel ⦋1⦌)))
                    ((((planar E).obj (1 : ℕ)).map
                      (loopIndexMap 1 (n := 1) (lineHom (SimplexCategory.δ (2 : Fin 3)))).op).app
                        (op ⦋0⦌) q₀)).app (op ⦋0⦌) S)) =
                SSet.π₀.mk (Handles.discValue W₁ orientedDisc) ∧
              SSet.π₀.mk (((Dualizable.placeInv (A₁.obj (1 : ℕ)) (op ⦋1⦌)).app (op ⦋1⦌)).app
                  (op ⦋0⦌) ((symmMonoidalFun.evalAt A₁ (op (loopIndex 1 (n := 1) (lineLevel ⦋1⦌)))
                    ((((planar E).obj (1 : ℕ)).map
                      (loopIndexMap 1 (n := 1) (lineHom (SimplexCategory.δ (0 : Fin 3)))).op).app
                        (op ⦋0⦌) q₀)).app (op ⦋0⦌) S)) =
                SSet.π₀.mk (Handles.discValue W₁ reversedDisc) := by
  let _ := colourAction (H := Matrix.rotationGroup 2) (Q := Q) B W₀
  let _ := CobordismGeneral.StructureGroup.pullbackAction
    (isPrincipalBundle_prodMap B hψ.1 W₀ fun _ _ _ _ => rfl)
    (ColourBase.toProd : C(ColourBase X B, X × B))
  have := (isClassifyingReduction_colourFrame B hψ W₀ hne hW).1.continuousSMul
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 2 A (Matrix.rotationGroup.inclusion 2)
  intro H T hT
  obtain ⟨W, c, hc, hcq, hfr, hval⟩ :=
    Stabilise.exists_oriented_constantColour hA hψ W₀ hne hW b H T hT
  obtain ⟨p, g, A', t, hbtw, hsupp, hg, hA', hpos, hmem, hav, hlong, hfaces⟩ :=
    exists_cutSphere hψ
  let q₀ : (lengthCells (planar E) ⦋2⦌) _⦋0⦌ :=
    (((planar E).obj (1 : ℕ)).map (Bridge.cellPlaceHom (n := 0) ⦋1⦌ ⦋2⦌).op).app (op ⦋0⦌) t
  have hplanar : ∀ {A₁ : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2},
      (∀ d, SSet.KanComplex ((Functor.uncurry.obj A₁).obj d)) →
      ∀ (S : (symmMonoidalFun (planar E) A₁).Obj)
        (W₁ : (coherentNat (fieldBord (structureClassType 2 (Signs 2)))
          (Functor.uncurry.obj A₁)) _⦋0⦌)
        (c : C(OrthonormalFrameB 2 E, Signs 2))
        (hc : ∀ (g : Matrix.orthogonalGroup (Fin 2) ℝ) f, c (g • f) = g • c f),
        (∀ u, c (φ u) = QuotientGroup.mk 1) →
        (∀ (K : (Fin 2 → SimplexCategory)ᵒᵖ) (x : (((planar E).obj (1 : ℕ)).obj K) _⦋0⦌),
          SSet.π₀.mk ((symmMonoidalFun.evalAt A₁ K x).app (op ⦋0⦌) S) =
            SSet.π₀.mk ((coherentNat.evalAt (((1 : ℕ), K) : SegalGamma × _)
              (((strToFieldBord E ≫ fieldBordMap (mapPoint c hc) (isAdmissible_mapPoint c hc)).app
                (((1 : ℕ), K) : SegalGamma × _)).app (op ⦋0⦌) x)).app (op ⦋0⦌) W₁)) →
        let face (j : Fin 3) := ((Dualizable.placeInv (A₁.obj (1 : ℕ)) (op ⦋1⦌)).app
          (op ⦋1⦌)).app (op ⦋0⦌) ((symmMonoidalFun.evalAt A₁
            (op (loopIndex 1 (n := 1) (lineLevel ⦋1⦌)))
            ((((planar E).obj (1 : ℕ)).map
              (loopIndexMap 1 (n := 1) (lineHom (SimplexCategory.δ j))).op).app (op ⦋0⦌) q₀)).app
                (op ⦋0⦌) S)
        SSet.π₀.mk (face 2) = SSet.π₀.mk (Handles.discValue W₁ orientedDisc) ∧
          SSet.π₀.mk (face 0) = SSet.π₀.mk (Handles.discValue W₁ reversedDisc) := by
    intro A₁ hk S W₁ c hc hcq hS face
    obtain ⟨hlow, hup⟩ := hfaces c hc hcq
    have hface : ∀ j : Fin 3, face j = (symmMonoidalFun.evalAt A₁ (op (cellIndex 1 1))
        ((((planar E).obj (1 : ℕ)).map (faceMap j).op).app (op ⦋0⦌) t)).app (op ⦋0⦌) S :=
      fun j => by
        have e := congrArg (fun f => (((planar E).obj (1 : ℕ)).map (Quiver.Hom.op f)).app
          (op ⦋0⦌) t) (Bridge.cellPlaceHom_naturality (n := 0) (𝟙 ⦋1⦌) (SimplexCategory.δ j))
        simp only [op_comp, Functor.map_comp, NatTrans.comp_app_apply] at e
        refine (congrArg (fun x => ((Dualizable.placeInv (A₁.obj (1 : ℕ)) (op ⦋1⦌)).app
          (op ⦋1⦌)).app (op ⦋0⦌) ((symmMonoidalFun.evalAt A₁
            (op (loopIndex 1 (n := 1) (lineLevel ⦋1⦌))) x).app (op ⦋0⦌) S)) e).trans ?_
        refine map_evalAt_map_eqToHom (R := planar E) (A := A₁) S
          (funext fun i => by fin_cases i <;> rfl) ?_ ?_ _
        · exact funext fun i => by rw [CategoryTheory.Functor.eqToHom_proj]; fin_cases i <;> rfl
        · exact funext fun i => by rw [CategoryTheory.Functor.eqToHom_proj]; fin_cases i <;> rfl
    refine ⟨?_, ?_⟩
    · rw [hface 2]
      refine (hS (op (cellIndex 1 1)) _).trans ?_
      rw [discValue_eq]
      exact π₀_mk_evalAt_congr hk W₁ ((congrArg SSet.π₀.mk hlow).trans
        (Extension.π₀_mk_lowerMember.trans π₀_mk_squareMember_orientedDisc.symm))
    · rw [hface 0]
      refine (hS (op (cellIndex 1 1)) _).trans ?_
      rw [discValue_eq]
      exact π₀_mk_evalAt_congr hk W₁ ((congrArg SSet.π₀.mk hup).trans
        (Extension.π₀_mk_upperMember.trans π₀_mk_maximumMember.symm))
  -- the theory at one colour
  let S := (Stabilise.precompCore (Stabilise.constantColour (E := E) b)).app (op ⦋0⦌) T
  have hS : ∀ (K : (Fin 2 → SimplexCategory)ᵒᵖ) (x : (((planar E).obj (1 : ℕ)).obj K) _⦋0⦌),
      (symmMonoidalFun.evalAt A K x).app (op ⦋0⦌) S =
        (symmMonoidalFun.evalAt A K (paint b x)).app (op ⦋0⦌) T := fun K x =>
    congrArg (fun t => t.app (op ⦋0⦌) T) (coherentNat.precomp_evalAt
      (Functor.uncurry.map (Stabilise.constantColour (E := E) b) ▷ _)
      (((1 : ℕ), K) : SegalGamma × _) _)
  obtain ⟨hone, htwo⟩ := hplanar (fun d => (hA.2 d.1).2.1 d.2.unop) S W c hc hcq fun K x =>
    (congrArg SSet.π₀.mk (hS K x)).trans (hval K x)
  refine ⟨p, g, A', hbtw, hsupp, hg, hA', hpos, hmem, W, paint b q₀,
    hasUnitFaces_of_avoids (k := 1) (m := 1)
      (fun y hy => hav y ((GraphInf.support_image_colour _ _).le hy)),
    (map_paint b _ _).trans (congrArg (paint b) hlong), ?_, ?_, hfr,
    q₀, rfl, hplanar⟩
  · rw [map_paint, ← hS]
    exact hone
  · rw [map_paint, ← hS]
    exact htwo

end Halves

end FusionFieldTheory.Normalisation

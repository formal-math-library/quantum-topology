import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingInvariance
import Canon.Lemmas.DerivedGeometry.EtaleLift.CycleBounding
import Canon.Lemmas.DerivedGeometry.ReducedPoints.KoszulTower
import Canon.Lemmas.DerivedGeometry.ReducedPoints.NilpotentBounding

/-!
# Maps out of the Koszul algebras of powers

A map out of the Koszul algebra of the `n`th powers of a list of cycles `f` into `S ⊗ Ω(Δᵐ)` is a
map out of `A` with a primitive of the `n`th power of the image of each `f`.  So once the image of
each `f` is nilpotent in homology at one vertex, a sphere of such maps with a filler out of `A`
has a filler over it after raising the exponent: the colimit of the mapping spaces out of the
Koszul algebras maps by a trivial fibration to the components where the cycles are nilpotent.

## Main results

* `CommDGAlgCat.exists_vertex_fill_koszulStage`: vertices.
* `CommDGAlgCat.exists_fill_koszulStage`: spheres.
-/

universe u

open CategoryTheory Opposite Simplicial DerivedGeometry

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {A B : CommDGAlgCat.{u} k} {S : CommDGAlgCat.{u} k} {p : ℕ}

/-- A family of maps into the faces of `S ⊗ Ω(Δ^•)` agrees where the faces meet. -/
def IsMapSphere (s : Fin (p + 2) → (B ⟶ (tensorForms S).obj (op ⦋p⦌))) : Prop :=
  ∀ (N : ℤ) (b : B.obj.carrier) (hb : b ∈ B.obj.deg N),
    IsSphere (A := formsPart S N) fun j => ⟨(s j).hom.toAlgHom b, (s j).hom.map_mem hb⟩

/-- Composition keeps spheres. -/
theorem IsMapSphere.comp {s : Fin (p + 2) → (B ⟶ (tensorForms S).obj (op ⦋p⦌))}
    (hs : IsMapSphere s) (g : A ⟶ B) : IsMapSphere fun j => g ≫ s j :=
  fun N _ ha => hs N _ (g.hom.map_mem ha)

/-- In a sphere of maps the values of an element of degree one form a sphere. -/
theorem IsMapSphere.degreeOne {s : Fin (p + 2) → (B ⟶ (tensorForms S).obj (op ⦋p⦌))}
    (hs : IsMapSphere s) {b : B.obj.carrier} (hb : b ∈ B.obj.deg 1) :
    IsSphere (A := DerivedGeometry.degreeOne S) fun j =>
      ⟨(s j).hom.toAlgHom b, (s j).hom.map_mem hb⟩ := by
  cases p with
  | zero => trivial
  | succ p => exact fun a c hac => Subtype.ext (congrArg Subtype.val (hs 1 b hb a c hac) :)

variable [Algebra ℚ k] (l : List (zeroCycles A))

/-- The image of `f` under the map `t` is nilpotent in homology at the vertex `θ`. -/
def IsNilpotentAt {d : SimplexCategoryᵒᵖ} (t : A ⟶ (tensorForms S).obj d) (θ : d ⟶ op ⦋0⦌)
    (f : zeroCycles A) : Prop :=
  IsNilpotent (toZeroHomology _ (zeroCyclesMap (t ≫ (tensorForms S).map θ) f))

variable {l}

omit [Algebra ℚ k] in
/-- A cycle that is nilpotent in homology has a power with a primitive. -/
theorem exists_pow_eq_d {T : CommDGAlgCat.{u} k} {x : zeroCycles T}
    (hx : IsNilpotent (toZeroHomology T x)) :
    ∃ (N : ℕ) (g : T.obj.deg 1), T.obj.d g.1 = (x ^ N).1 := by
  obtain ⟨N, hN⟩ := hx
  rw [← map_pow] at hN
  obtain ⟨g, hg, e⟩ := (Ideal.Quotient.eq_zero_iff_mem (I := zeroBoundaries T)).1 hN
  exact ⟨N, ⟨g, hg⟩, e⟩

omit [Algebra ℚ k] in
/-- A primitive of a power of a cycle gives one of any higher power. -/
theorem exists_d_eq_pow_add {T : CommDGAlgCat.{u} k} {x : zeroCycles T} {N : ℕ} (g : T.obj.deg 1)
    (hg : T.obj.d g.1 = (x ^ N).1) (c : ℕ) :
    ∃ y : T.obj.deg 1, y.1 = (x ^ c).1 * g.1 ∧ T.obj.d y.1 = (x ^ (c + N)).1 := by
  refine ⟨⟨(x ^ c).1 * g.1, by simpa using SetLike.mul_mem_graded (x ^ c).2.1 g.2⟩, rfl, ?_⟩
  rw [T.obj.d_mul g.1 (x ^ c).2.1, (x ^ c).2.2, zero_mul, zero_add, Int.negOnePow_zero,
    Units.val_one, one_smul, hg, ← Subalgebra.coe_mul, ← pow_add]

/-- The transition map of `adjoinPowers` on the generator. -/
theorem powerMap_oddGenerator (F : ℕᵒᵖ ⥤ CommDGAlgCat.{u} k) (w : ∀ n, zeroCycles (F.obj (op n)))
    (hw : ∀ {n m : ℕ} (h : n ≤ m), zeroCyclesMap (towerMap F h) (w m) = w n) {n m : ℕ}
    (h : n ≤ m) :
    (powerMap F w hw h).hom.toAlgHom (oddGenerator (w m ^ m)) =
      (toAdjoinOdd (w n ^ n)).hom.toAlgHom (w n ^ (m - n)).1 * oddGenerator (w n ^ n) := by
  refine (powerMap_apply F w hw h (⟨0, 1⟩ : OddExtension _)).trans ?_
  refine ((adjoinOdd_eq _ _).trans ?_).trans rfl
  simp

omit [Algebra ℚ k] in
/-- The maps from the base commute with the transition maps. -/
@[reassoc]
theorem TowerUnder.base_towerMap (T : TowerUnder A) {n m : ℕ} (h : n ≤ m) :
    T.base.app (op m) ≫ towerMap T.tower h = T.base.app (op n) :=
  (T.base.naturality (homOfLE h).op).symm.trans (Category.id_comp _)

/-- A map out of `A` at a vertex where the cycles are nilpotent extends to the Koszul algebras of
high powers. -/
theorem exists_vertex_fill_koszulStage (t : A ⟶ (tensorForms S).obj (op ⦋0⦌))
    (hnil : ∀ f ∈ l, IsNilpotentAt t (𝟙 _) f) (n : ℕ) :
    ∃ n', n ≤ n' ∧ ∃ u : (koszulStage l).tower.obj (op n') ⟶ (tensorForms S).obj (op ⦋0⦌),
      (koszulStage l).base.app (op n') ≫ u = t := by
  induction l with
  | nil => exact ⟨n, le_rfl, t, Category.id_comp t⟩
  | cons f l ih =>
    obtain ⟨n₁, hn, u, hu⟩ := ih (fun g hg => hnil g (List.mem_cons_of_mem f hg))
    let T := koszulStage l
    obtain ⟨N, g, hg⟩ := exists_pow_eq_d (hnil f List.mem_cons_self)
    rw [(tensorForms S).map_id, Category.comp_id] at hg
    obtain ⟨y, -, hy⟩ := exists_d_eq_pow_add g hg n₁
    let w := fun n => zeroCyclesMap (T.base.app (op n)) f
    let u' := towerMap T.tower (Nat.le_add_right n₁ N) ≫ u
    have hu' : T.base.app (op (n₁ + N)) ≫ u' = t := by
      rw [TowerUnder.base_towerMap_assoc, hu]
    obtain ⟨v, hv, -⟩ := exists_desc_adjoinOdd (w (n₁ + N) ^ (n₁ + N)) u' y
      (hy.trans (congrArg Subtype.val (by
        rw [← hu', map_pow]
        rfl : zeroCyclesMap t f ^ (n₁ + N) = zeroCyclesMap u' (w (n₁ + N) ^ (n₁ + N)))))
    refine ⟨n₁ + N, hn.trans (Nat.le_add_right _ _), v, ?_⟩
    show (T.base.app _ ≫ toAdjoinOdd _) ≫ v = t
    rw [Category.assoc, hv, hu']

/-- One generator: a sphere of maps out of `(F n)[y]` with a filler out of a later stage of `F`
has a filler at a still later stage, when `w` is nilpotent at a vertex. -/
theorem exists_fill_adjoinPowers (F : ℕᵒᵖ ⥤ CommDGAlgCat.{u} k)
    (w : ∀ n, zeroCycles (F.obj (op n)))
    (hw : ∀ {n m : ℕ} (h : n ≤ m), zeroCyclesMap (towerMap F h) (w m) = w n) {n n₁ : ℕ}
    (h₁ : n ≤ n₁) (s : Fin (p + 2) → (adjoinOdd (w n ^ n) ⟶ (tensorForms S).obj (op ⦋p⦌)))
    (hs : IsMapSphere s) (u₁ : F.obj (op n₁) ⟶ (tensorForms S).obj (op ⦋p + 1⦌))
    (hu₁ : ∀ j, u₁ ≫ (tensorForms S).map (SimplexCategory.δ j).op =
      towerMap F h₁ ≫ toAdjoinOdd (w n ^ n) ≫ s j)
    (θ : op ⦋p + 1⦌ ⟶ op ⦋0⦌) (hnil : IsNilpotentAt u₁ θ (w n₁)) :
    ∃ N, ∃ u : adjoinOdd (w (N + n₁) ^ (N + n₁)) ⟶ (tensorForms S).obj (op ⦋p + 1⦌),
      toAdjoinOdd (w (N + n₁) ^ (N + n₁)) ≫ u = towerMap F (Nat.le_add_left n₁ N) ≫ u₁ ∧
        ∀ j, u ≫ (tensorForms S).map (SimplexCategory.δ j).op =
          powerMap F w hw (h₁.trans (Nat.le_add_left n₁ N)) ≫ s j := by
  let D := cycleBounding S
  let x : zeroCycles ((tensorForms S).obj (op ⦋p + 1⦌)) := zeroCyclesMap u₁ (w n₁)
  let s₁ := fun j => powerMap F w hw h₁ ≫ s j
  have hpm : ∀ {a b : ℕ} (h : a ≤ b), toAdjoinOdd (w b ^ b) ≫ powerMap F w hw h =
      towerMap F h ≫ toAdjoinOdd (w a ^ a) := fun h =>
    ((toAdjoinPowers F w hw).naturality (homOfLE h).op).symm
  have hs₁ : ∀ j, toAdjoinOdd (w n₁ ^ n₁) ≫ s₁ j =
      u₁ ≫ (tensorForms S).map (SimplexCategory.δ j).op := fun j => by
    rw [hu₁ j, ← Category.assoc, hpm h₁, Category.assoc]
  have hx : ∀ j (N : ℕ), zeroCyclesMap (toAdjoinOdd (w n₁ ^ n₁) ≫ s₁ j) (w n₁ ^ N) =
      ((cycleAlgebra S).δ j x) ^ N := fun j N => by
    rw [hs₁ j, map_pow]
    rfl
  let y : Fin (p + 2) → D.Y _⦋p⦌ := fun j =>
    ⟨(s₁ j).hom.toAlgHom (oddGenerator (w n₁ ^ n₁)), (s₁ j).hom.map_mem (oddGenerator_mem _)⟩
  have hy : IsSphere y := (hs.comp _).degreeOne (oddGenerator_mem _)
  have hyx : ∀ j, D.dX _ (y j) = ((cycleAlgebra S).δ j x) ^ n₁ := fun j => by
    rw [← hx j n₁]
    refine Subtype.ext ?_
    show ((tensorForms S).obj (op ⦋p⦌)).obj.d ((s₁ j).hom.toAlgHom (oddGenerator (w n₁ ^ n₁))) = _
    rw [← (s₁ j).hom.map_d, d_oddGenerator]
    rfl
  obtain ⟨N, g, hg⟩ := exists_pow_eq_d hnil
  obtain ⟨z, hz, hzy⟩ := D.exists_fill_raised θ (x := x) (N := N) ⟨g, Subtype.ext hg⟩ y hy hyx
  have hxN : zeroCyclesMap (towerMap F (Nat.le_add_left n₁ N) ≫ u₁) (w (N + n₁) ^ (N + n₁)) =
      x ^ (N + n₁) := by
    rw [map_pow]
    exact congrArg (fun a : zeroCycles (F.obj (op n₁)) => zeroCyclesMap u₁ a ^ (N + n₁))
      (hw (Nat.le_add_left n₁ N))
  obtain ⟨u, hu, hugen⟩ := exists_desc_adjoinOdd (w (N + n₁) ^ (N + n₁))
    (towerMap F (Nat.le_add_left n₁ N) ≫ u₁) z
    ((congrArg Subtype.val hz).trans (congrArg Subtype.val hxN.symm))
  have hact : ∀ j, ((tensorForms S).map (SimplexCategory.δ j).op).hom.toAlgHom z.1 =
      (((cycleAlgebra S).δ j x) ^ N).1 * (y j).1 := fun j =>
    congrArg Subtype.val (hzy j)
  refine ⟨N, u, hu, fun j => ?_⟩
  refine Eq.trans (b := powerMap F w hw (Nat.le_add_left n₁ N) ≫ s₁ j) ?_ ?_
  · refine adjoinOdd_hom_ext _ ?_ ?_
    · rw [← Category.assoc, hu, ← Category.assoc (toAdjoinOdd _), hpm, Category.assoc,
        Category.assoc, hs₁ j]
    · show ((tensorForms S).map (SimplexCategory.δ j).op).hom.toAlgHom
          (u.hom.toAlgHom (oddGenerator _)) =
        (s₁ j).hom.toAlgHom ((powerMap F w hw _).hom.toAlgHom (oddGenerator _))
      rw [hugen, powerMap_oddGenerator, map_mul, Nat.add_sub_cancel]
      refine ((hact j).trans ?_)
      exact congrArg (· * (s₁ j).hom.toAlgHom (oddGenerator (w n₁ ^ n₁)))
        (congrArg Subtype.val (hx j N)).symm
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ s j)
      ((adjoinPowers F w hw).map_comp (homOfLE (Nat.le_add_left n₁ N)).op (homOfLE h₁).op).symm)

/-- **Spheres of maps out of the Koszul algebras fill after raising the exponent**: over a filler
out of `A` at a vertex of which the cycles are nilpotent. -/
theorem exists_fill_koszulStage {n : ℕ}
    (s : Fin (p + 2) → ((koszulStage l).tower.obj (op n) ⟶ (tensorForms S).obj (op ⦋p⦌)))
    (hs : IsMapSphere s) (t : A ⟶ (tensorForms S).obj (op ⦋p + 1⦌))
    (hst : ∀ j, (koszulStage l).base.app (op n) ≫ s j =
      t ≫ (tensorForms S).map (SimplexCategory.δ j).op)
    (θ : op ⦋p + 1⦌ ⟶ op ⦋0⦌) (hnil : ∀ f ∈ l, IsNilpotentAt t θ f) :
    ∃ n', ∃ h : n ≤ n',
      ∃ u : (koszulStage l).tower.obj (op n') ⟶ (tensorForms S).obj (op ⦋p + 1⦌),
        (koszulStage l).base.app (op n') ≫ u = t ∧
          ∀ j, u ≫ (tensorForms S).map (SimplexCategory.δ j).op =
            towerMap (koszulStage l).tower h ≫ s j := by
  induction l generalizing n with
  | nil =>
    refine ⟨n, le_rfl, t, Category.id_comp t, fun j => ?_⟩
    exact (hst j).symm.trans ((congrArg (· ≫ s j) ((koszulStage []).tower.map_id (op n))).symm)
  | cons f l ih =>
    let T := koszulStage l
    let w := fun n => zeroCyclesMap (T.base.app (op n)) f
    let s₀ : Fin (p + 2) → (adjoinOdd (w n ^ n) ⟶ (tensorForms S).obj (op ⦋p⦌)) := s
    obtain ⟨n₁, h₁, u₁, hu₁, hu₁s⟩ := ih (fun j => toAdjoinOdd (w n ^ n) ≫ s₀ j) (hs.comp _)
      (fun j => (Category.assoc _ _ _).symm.trans (hst j))
      fun g hg => hnil g (List.mem_cons_of_mem f hg)
    have hnil₁ : IsNilpotentAt u₁ θ (w n₁) := by
      show IsNilpotentAt (T.base.app (op n₁) ≫ u₁) θ f
      rw [hu₁]
      exact hnil f List.mem_cons_self
    obtain ⟨N, u, hu, hus⟩ := exists_fill_adjoinPowers T.tower w
      (fun h => T.zeroCyclesMap_base f h) h₁ s₀ hs u₁ hu₁s θ hnil₁
    refine ⟨N + n₁, h₁.trans (Nat.le_add_left n₁ N), u, ?_, hus⟩
    show (T.base.app _ ≫ toAdjoinOdd _) ≫ u = t
    rw [Category.assoc, hu, TowerUnder.base_towerMap_assoc, hu₁]

end CommDGAlgCat

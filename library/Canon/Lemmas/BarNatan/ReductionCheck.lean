import Canon.Lemmas.BarNatan.CircleContraction
import Canon.Lemmas.BarNatan.LabelCobordism
import Canon.Lemmas.BarNatan.MatReduction

/-!
# Deciding the identities behind the chain maps of the Reidemeister moves

The chain maps of the second and third Reidemeister moves are the matrices
`(1 - h d) ι (1 - d' h')` of `BarNatan.reducedMap`, built from the differentials of two cubes of
smoothings, the homotopies that contract a circle and an identification of the other smoothings.
That these matrices commute with the differentials and are mutually inverse up to homotopy
follows (`Canon/Lemmas/BarNatan/ReducedMatrix.lean`) from finitely many identities between
composites of explicit cobordisms.  This file states these identities for a cube of smoothings
whose edge cobordisms are given (`BarNatan.CobCube`), in a decidable form
(`BarNatan.CobCube.Check`), and proves that they make up the data of a reduction
(`BarNatan.CobCube.isReduction`).

Signed cobordisms are handled as lists of pairs of a sign and a cobordism
(`BarNatan.termSum`), so that both sides of an identity between sums of composites are computed
as lists and compared.
-/

open CategoryTheory

namespace BarNatan

variable {k : ℕ}

section Terms

variable {O O' O'' : Smoothing k}

/-- The morphism of `Cob3l k` given by a list of cobordisms with integer coefficients: their
combination. -/
noncomputable def termSum (l : List (ℤ × Cobordism O O')) : Cob3l.of O ⟶ Cob3l.of O' :=
  (l.map fun p => p.1 • Cob3l.homMk p.2).sum

/-- The list of the composites of the terms of two lists, the coefficients being multiplied. -/
def compTerms (l : List (ℤ × Cobordism O O')) (l' : List (ℤ × Cobordism O' O'')) :
    List (ℤ × Cobordism O O'') :=
  l.flatMap fun p => l'.map fun q => (p.1 * q.1, p.2.compSearch q.2)

/-- The list of the terms of a list with the opposite coefficients. -/
def negTerms (l : List (ℤ × Cobordism O O')) : List (ℤ × Cobordism O O') :=
  l.map fun p => (-p.1, p.2)

theorem termSum_nil : termSum ([] : List (ℤ × Cobordism O O')) = 0 := rfl

theorem termSum_cons (p : ℤ × Cobordism O O') (l : List (ℤ × Cobordism O O')) :
    termSum (p :: l) = p.1 • Cob3l.homMk p.2 + termSum l := by
  simp [termSum]

theorem termSum_singleton (z : ℤ) (C : Cobordism O O') :
    termSum [(z, C)] = z • Cob3l.homMk C := by
  simp [termSum]

theorem termSum_append (l l' : List (ℤ × Cobordism O O')) :
    termSum (l ++ l') = termSum l + termSum l' := by
  simp [termSum]

theorem termSum_negTerms (l : List (ℤ × Cobordism O O')) : termSum (negTerms l) = -termSum l := by
  induction l with
  | nil => simp [negTerms, termSum]
  | cons p l ih =>
    change termSum ((-p.1, p.2) :: negTerms l) = _
    rw [termSum_cons, termSum_cons, ih, neg_add, neg_smul]

theorem termSum_map_compSearch (p : ℤ × Cobordism O O') (l' : List (ℤ × Cobordism O' O'')) :
    termSum (l'.map fun q => (p.1 * q.1, p.2.compSearch q.2)) =
      (p.1 • Cob3l.homMk p.2) ≫ termSum l' := by
  induction l' with
  | nil => simp [termSum]
  | cons q l' ih =>
    rw [List.map_cons, termSum_cons, termSum_cons, ih, Preadditive.comp_add]
    congr 1
    rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, smul_smul, Cob3l.homMk_comp,
      Cobordism.comp_eq_compSearch, mul_comm]

theorem termSum_compTerms (l : List (ℤ × Cobordism O O')) (l' : List (ℤ × Cobordism O' O'')) :
    termSum (compTerms l l') = termSum l ≫ termSum l' := by
  induction l with
  | nil => simp [compTerms, termSum]
  | cons p l ih =>
    change termSum ((l'.map fun q => (p.1 * q.1, p.2.compSearch q.2)) ++ compTerms l l') = _
    rw [termSum_append, termSum_map_compSearch, ih, termSum_cons, Preadditive.add_comp]

end Terms

/-- The cobordism given by labels of the boundary points and one label for the loops of each
end, when the labels of the two ends of every arc agree; the connected surface of genus `0`
otherwise. -/
def Cobordism.ofPortLabel {O O' : Smoothing k} (t : Fin k → ℕ) (lb lt : ℕ) : Cobordism O O' :=
  if h : (∀ i, portLabel (O := O) (O' := O') t lb lt (Sum.inl i) =
        portLabel t lb lt (Sum.inl (O.pair i))) ∧
      (∀ i, portLabel (O := O) (O' := O') t lb lt (Sum.inl i) =
        portLabel t lb lt (Sum.inl (O'.pair i))) then
    Cobordism.ofLabel (portLabel t lb lt) h.1 h.2
  else Cobordism.ofLabel (fun _ => ()) (fun _ => rfl) (fun _ => rfl)

/-- The cobordism `Cobordism.ofPortLabel` is the cobordism given by the labels. -/
theorem Cobordism.ofPortLabel_eq {O O' : Smoothing k} (t : Fin k → ℕ) (lb lt : ℕ)
    (h : ∀ i, portLabel (O := O) (O' := O') t lb lt (Sum.inl i) =
      portLabel t lb lt (Sum.inl (O.pair i)))
    (h' : ∀ i, portLabel (O := O) (O' := O') t lb lt (Sum.inl i) =
      portLabel t lb lt (Sum.inl (O'.pair i))) :
    Cobordism.ofPortLabel t lb lt = Cobordism.ofLabel (portLabel t lb lt) h h' :=
  dif_pos ⟨h, h'⟩

/-- The surface with four disks removed behind the `4Tu` relation of a smoothing `O` with one
circle: a curtain over each arc, a disk bounded by the circle at the bottom and a disk bounded
by the circle at the top; the four disks are removed from the bottom disk, from the top disk,
from the curtain over the arc through the boundary point `x` and from the curtain over the arc
through the boundary point `y`. -/
def Cobordism.punctured (O : Smoothing k) (x y : Fin k) : Cobordism (O.addLoops 4) O :=
  Cobordism.ofLabel
    (puncturedLabel (fun q => min (q : ℕ) (O.pair q)) k (k + 1) (min (x : ℕ) (O.pair x))
      (min (y : ℕ) (O.pair y)))
    (fun i => ((congrArg (min ((O.pair i : Fin k) : ℕ)) (congrArg Fin.val (O.pair_pair i))).trans
      (min_comm _ _)).symm)
    (fun i => ((congrArg (min ((O.pair i : Fin k) : ℕ)) (congrArg Fin.val (O.pair_pair i))).trans
      (min_comm _ _)).symm)

/-- **The identities behind the homotopy that contracts a circle**, between composites of
cobordisms.  The smoothing `Cc` has a circle; `aC : A₀ ⟶ Cc` creates it and `dC : Cc ⟶ A₁`
merges it, `δ : Cc ⟶ A₀` caps it off and `β : A₁ ⟶ Cc` creates it by a cup.  The identities say
that `aC` followed by `δ` and `β` followed by `dC` are product cobordisms, that `β` followed by
`δ` has a closed sphere, and that the four cobordisms obtained from `D` by joining two of its
four further bottom loops by a tube and capping the other two are the product cobordism, `δ`,
`aC`, `dC`, `β` in a row, `dC` followed by `β` and `δ` followed by `aC`. -/
def CircleIds {A₀ Cc A₁ : Smoothing k} (aC : Cobordism A₀ Cc) (dC : Cobordism Cc A₁)
    (δ : Cobordism Cc A₀) (β : Cobordism A₁ Cc) (D : Cobordism (Cc.addLoops 4) Cc) : Prop :=
  aC.compSearch δ = Cobordism.id A₀ ∧ β.compSearch dC = Cobordism.id A₁ ∧
    0 ∈ (β.compSearch δ).closed ∧ (Cobordism.tube Cc 0 1).compSearch D = Cobordism.id Cc ∧
    (Cobordism.tube Cc 2 3).compSearch D = (δ.compSearch aC).compSearch (dC.compSearch β) ∧
    (Cobordism.tube Cc 0 2).compSearch D = dC.compSearch β ∧
    (Cobordism.tube Cc 1 3).compSearch D = δ.compSearch aC

instance CircleIds.instDecidable {A₀ Cc A₁ : Smoothing k} (aC : Cobordism A₀ Cc)
    (dC : Cobordism Cc A₁) (δ : Cobordism Cc A₀) (β : Cobordism A₁ Cc)
    (D : Cobordism (Cc.addLoops 4) Cc) : Decidable (CircleIds aC dC δ β D) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- **The identities behind the homotopy that contracts a circle, in `Cob3l`**: `aC ≫ δ = 1`,
`β ≫ dC = 1`, `β ≫ δ = 0` (relation `S`) and `(1 - δ ≫ aC) ≫ (1 - dC ≫ β) = 0` (relation
`4Tu`). -/
theorem CircleIds.hom {A₀ Cc A₁ : Smoothing k} {aC : Cobordism A₀ Cc} {dC : Cobordism Cc A₁}
    {δ : Cobordism Cc A₀} {β : Cobordism A₁ Cc} {D : Cobordism (Cc.addLoops 4) Cc}
    (h : CircleIds aC dC δ β D) :
    Cob3l.homMk aC ≫ Cob3l.homMk δ = 𝟙 _ ∧ Cob3l.homMk β ≫ Cob3l.homMk dC = 𝟙 _ ∧
    Cob3l.homMk β ≫ Cob3l.homMk δ = 0 ∧
    (𝟙 _ - Cob3l.homMk δ ≫ Cob3l.homMk aC) ≫ (𝟙 _ - Cob3l.homMk dC ≫ Cob3l.homMk β) = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Cob3l.homMk_comp, Cobordism.comp_eq_compSearch, h1, Cob3l.homMk_id]
  · rw [Cob3l.homMk_comp, Cobordism.comp_eq_compSearch, h2, Cob3l.homMk_id]
  · rw [Cob3l.homMk_comp, Cobordism.comp_eq_compSearch]
    exact Cob3l.homMk_eq_zero_of_sphere _ h3
  · have key := Cob3l.homMk_fourTu D
    rw [Cobordism.comp_eq_compSearch, Cobordism.comp_eq_compSearch, Cobordism.comp_eq_compSearch,
      Cobordism.comp_eq_compSearch, h4, h5, h6, h7, Cob3l.homMk_id,
      ← Cobordism.comp_eq_compSearch, ← Cobordism.comp_eq_compSearch,
      ← Cobordism.comp_eq_compSearch, ← Cob3l.homMk_comp, ← Cob3l.homMk_comp,
      ← Cob3l.homMk_comp] at key
    have key' : (Cob3l.homMk δ ≫ Cob3l.homMk aC) ≫ Cob3l.homMk dC ≫ Cob3l.homMk β =
        Cob3l.homMk dC ≫ Cob3l.homMk β + Cob3l.homMk δ ≫ Cob3l.homMk aC - 𝟙 _ := by
      rw [← key]
      abel
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id]
    rw [key']
    abel

/-- The differential of a commutative cube squares to zero. -/
theorem cubeDiff_comp_cubeDiff {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : (ι → Bool) → Smoothing k} {e : ∀ s s', Cob3l.of (X s) ⟶ Cob3l.of (X s')}
    (he : IsCommCube e) (lo : LinearOrder ι) : cubeDiff e lo ≫ cubeDiff e lo = 0 := by
  ext s s''
  rw [Mat_.comp_apply]
  exact cubeEdge_comp_sum e he lo s s''

/-- A cube of smoothings with `n` coordinates, together with a cobordism for every pair of
vertices, of which only those along the edges of the cube are used. -/
structure CobCube (k n : ℕ) where
  /-- The smoothing at a vertex. -/
  X : (Fin n → Bool) → Smoothing k
  /-- The cobordism between the smoothings at two vertices. -/
  cob : ∀ s s', Cobordism (X s) (X s')

namespace CobCube

variable {n n' : ℕ} (Q : CobCube k n) (Q' : CobCube k n')

/-- The matrix of the differential of a cube of smoothings and cobordisms. -/
noncomputable abbrev diff : cubeSum Q.X ⟶ cubeSum Q.X :=
  cubeDiff (fun s s' => Cob3l.homMk (Q.cob s s')) inferInstance

/-- The differential of a cube of smoothings and cobordisms is the differential of a cube of
morphisms with the same edge maps. -/
theorem diff_eq {e : ∀ s s', Cob3l.of (Q.X s) ⟶ Cob3l.of (Q.X s')}
    (h : ∀ s s', IsCubeEdge s s' → e s s' = Cob3l.homMk (Q.cob s s')) :
    Q.diff = cubeDiff e inferInstance :=
  (cubeEdge_congr h inferInstance).symm

/-- The signed edge map from `s` to `s'` as a list of terms: the cobordism of the edge with its
sign, or nothing when there is no edge. -/
def edgeTerms (s s' : Fin n → Bool) : List (ℤ × Cobordism (Q.X s) (Q.X s')) :=
  if IsCubeEdge s s' then [(cubeSign inferInstance s s', Q.cob s s')] else []

/-- The entry of the homotopy of a circle from `s` to `t` as a list of terms: the disks with
the sign of the edge from `t` to `s`. -/
def diskTerms (s t : Fin n → Bool) : List (ℤ × Cobordism (Q.X s) (Q.X t)) :=
  [(cubeSign inferInstance t s, Cobordism.disks (Q.X s) (Q.X t))]

/-- The entry from `a` to `a'` of the reduced differential `d - d h d` of a cube whose circle
is contracted by the homotopy `h` at `bot`, `circ`, `top`, as a list of terms: the edge from `a`
to `a'`, minus the path through `circ` and `bot`, minus the path through `top` and `circ`. -/
def reducedTerms (bot circ top a a' : Fin n → Bool) : List (ℤ × Cobordism (Q.X a) (Q.X a')) :=
  Q.edgeTerms a a' ++
    (negTerms (compTerms (Q.edgeTerms a circ)
        (compTerms (Q.diskTerms circ bot) (Q.edgeTerms bot a'))) ++
      negTerms (compTerms (Q.edgeTerms a top)
        (compTerms (Q.diskTerms top circ) (Q.edgeTerms circ a'))))

/-- The vertex `a` is one of the three vertices of a circle, if any. -/
def Contracted : Option ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)) →
    (Fin n → Bool) → Prop
  | none, _ => False
  | some c, a => a = c.1 ∨ a = c.2.1 ∨ a = c.2.2

instance (c : Option ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool))) :
    DecidablePred (Contracted c) := fun a =>
  match c with
  | none => isFalse id
  | some c => inferInstanceAs (Decidable (a = c.1 ∨ a = c.2.1 ∨ a = c.2.2))

/-- The homotopy of a cube with a circle at the three given vertices, and zero for a cube
without a circle. -/
noncomputable def homotopy :
    Option ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)) → (cubeSum Q.X ⟶ cubeSum Q.X)
  | none => 0
  | some c => circleHomotopy Q.X inferInstance c.1 c.2.1 c.2.2

/-- The entry from `a` to `a'` of the reduced differential of a cube with or without a circle,
as a list of terms. -/
def optReducedTerms (c : Option ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)))
    (a a' : Fin n → Bool) : List (ℤ × Cobordism (Q.X a) (Q.X a')) :=
  match c with
  | none => Q.edgeTerms a a'
  | some c => Q.reducedTerms c.1 c.2.1 c.2.2 a a'

/-- **The identities of a side with a circle**: the three vertices are joined by two edges, and
the cobordisms of these edges, the cap and the cup of the circle satisfy `BarNatan.CircleIds`,
the four disks being removed next to the arcs through the boundary points `x` and `y`. -/
def SideCheck (bot circ top : Fin n → Bool) (x y : Fin k) : Prop :=
  IsCubeEdge bot circ ∧ IsCubeEdge circ top ∧
    CircleIds (Q.cob bot circ) (Q.cob circ top) (Cobordism.disks (Q.X circ) (Q.X bot))
      (Cobordism.disks (Q.X top) (Q.X circ)) (Cobordism.punctured (Q.X circ) x y)

instance (bot circ top : Fin n → Bool) (x y : Fin k) : Decidable (Q.SideCheck bot circ top x y) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- **The identities of a side with or without a circle.** -/
def OptSideCheck : Option ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)) → Fin k → Fin k →
    Prop
  | none, _, _ => True
  | some c, x, y => Q.SideCheck c.1 c.2.1 c.2.2 x y

instance (c : Option ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool))) (x y : Fin k) :
    Decidable (Q.OptSideCheck c x y) :=
  match c with
  | none => isTrue trivial
  | some c => inferInstanceAs (Decidable (Q.SideCheck c.1 c.2.1 c.2.2 x y))

/-- **The identities of the identification**: off the vertices of the circles, `τ` is a
bijection that shifts the heights by `δ`, the signs are `1` or `-1`, and the cobordisms made of
disks between the smoothings at `a` and at `τ a` have degree `0` and are mutually inverse. -/
def IdentCheck (bot circ top : Fin n → Bool)
    (c' : Option ((Fin n' → Bool) × (Fin n' → Bool) × (Fin n' → Bool)))
    (τ : (Fin n → Bool) → Fin n' → Bool) (ε : (Fin n → Bool) → ℤ) (δ : ℤ) : Prop :=
  (∀ a a', ¬ Contracted (some (bot, circ, top)) a → ¬ Contracted (some (bot, circ, top)) a' →
      τ a = τ a' → a = a') ∧
    (∀ b, ¬ Contracted c' b → ∃ a, ¬ Contracted (some (bot, circ, top)) a ∧ τ a = b) ∧
    ∀ a, ¬ Contracted (some (bot, circ, top)) a →
      ¬ Contracted c' (τ a) ∧ (cubeHeight (τ a) : ℤ) = cubeHeight a + δ ∧
        (ε a = 1 ∨ ε a = -1) ∧ (Cobordism.disks (Q.X a) (Q'.X (τ a))).degree = 0 ∧
        (Cobordism.disks (Q.X a) (Q'.X (τ a))).compSearch
            (Cobordism.disks (Q'.X (τ a)) (Q.X a)) = Cobordism.id _ ∧
        (Cobordism.disks (Q'.X (τ a)) (Q.X a)).compSearch
            (Cobordism.disks (Q.X a) (Q'.X (τ a))) = Cobordism.id _

instance (bot circ top : Fin n → Bool)
    (c' : Option ((Fin n' → Bool) × (Fin n' → Bool) × (Fin n' → Bool)))
    (τ : (Fin n → Bool) → Fin n' → Bool) (ε : (Fin n → Bool) → ℤ) (δ : ℤ) :
    Decidable (Q.IdentCheck Q' bot circ top c' τ ε δ) := by
  unfold IdentCheck
  refine @instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ ?_)
  · infer_instance
  · infer_instance
  · refine @Fintype.decidableForallFintype _ _ (fun a => ?_) _
    refine @instDecidableForall _ _ ?_ ?_
    · infer_instance
    · refine @instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_
        (@instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ ?_))))
      · infer_instance
      · infer_instance
      · infer_instance
      · infer_instance
      · infer_instance
      · infer_instance

/-- **The degrees of the edges**: the cobordism of every edge has degree `-1`, as a saddle. -/
def EdgeDegCheck : Prop :=
  ∀ s s', IsCubeEdge s s' → (Q.cob s s').degree = -1

instance : Decidable Q.EdgeDegCheck :=
  inferInstanceAs (Decidable (∀ _ _, _ → _))

/-- **The identities of the reduced differentials**: off the vertices of the circles, the
identification commutes with the reduced differentials of the two sides, term by term. -/
def CommCheck (bot circ top : Fin n → Bool)
    (c' : Option ((Fin n' → Bool) × (Fin n' → Bool) × (Fin n' → Bool)))
    (τ : (Fin n → Bool) → Fin n' → Bool) (ε : (Fin n → Bool) → ℤ) : Prop :=
  ∀ a a', ¬ Contracted (some (bot, circ, top)) a → ¬ Contracted (some (bot, circ, top)) a' →
    compTerms (Q.reducedTerms bot circ top a a')
        [(ε a', Cobordism.disks (Q.X a') (Q'.X (τ a')))] =
      compTerms [(ε a, Cobordism.disks (Q.X a) (Q'.X (τ a)))]
        (Q'.optReducedTerms c' (τ a) (τ a'))

instance (bot circ top : Fin n → Bool)
    (c' : Option ((Fin n' → Bool) × (Fin n' → Bool) × (Fin n' → Bool)))
    (τ : (Fin n → Bool) → Fin n' → Bool) (ε : (Fin n → Bool) → ℤ) :
    Decidable (Q.CommCheck Q' bot circ top c' τ ε) :=
  inferInstanceAs (Decidable (∀ _ _, _ → _ → _))

section Sound

variable {bot circ top : Fin n → Bool}
  {c' : Option ((Fin n' → Bool) × (Fin n' → Bool) × (Fin n' → Bool))}
  {τ : (Fin n → Bool) → Fin n' → Bool} {ε : (Fin n → Bool) → ℤ} {δ : ℤ} {x y x' y' : Fin k}

/-- The sign of an edge of the cube squares to one. -/
theorem cubeSign_mul_self {ι : Type} [Fintype ι] (lo : LinearOrder ι) (s s' : ι → Bool) :
    cubeSign lo s s' * cubeSign lo s s' = 1 := by
  unfold cubeSign
  rw [← mul_pow]
  norm_num

/-- The composite of two multiples of morphisms. -/
theorem zsmul_comp_zsmul {C : Type*} [Category C] [Preadditive C] {A B D : C} (z z' : ℤ)
    (f : A ⟶ B) (g : B ⟶ D) : (z • f) ≫ (z' • g) = (z * z') • (f ≫ g) := by
  rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul]

/-- The list of terms of an edge gives the entry of the differential. -/
theorem termSum_edgeTerms (s s' : Fin n → Bool) : termSum (Q.edgeTerms s s') = Q.diff s s' := by
  unfold edgeTerms
  by_cases h : IsCubeEdge s s'
  · rw [if_pos h, termSum_singleton]
    exact (cubeEdge_eq (fun s s' => Cob3l.homMk (Q.cob s s')) inferInstance h).symm
  · rw [if_neg h, termSum_nil]
    exact (cubeEdge_eq_zero (fun s s' => Cob3l.homMk (Q.cob s s')) inferInstance h).symm

/-- The entries of the homotopy of a circle: the disks with the sign of the reversed edge. -/
noncomputable abbrev disk (s t : Fin n → Bool) : Cob3l.of (Q.X s) ⟶ Cob3l.of (Q.X t) :=
  cubeSign inferInstance t s • Cob3l.homMk (Cobordism.disks (Q.X s) (Q.X t))

/-- The list of terms of the disks gives the entry of the homotopy. -/
theorem termSum_diskTerms (s t : Fin n → Bool) : termSum (Q.diskTerms s t) = Q.disk s t :=
  termSum_singleton _ _

/-- The homotopy of a circle is the matrix with the two entries cap and cup. -/
theorem circleHomotopy_eq (bot circ top : Fin n → Bool) :
    circleHomotopy Q.X inferInstance bot circ top = capCupMat Q.disk bot circ top :=
  rfl

/-- An edge of the cube joins different vertices. -/
theorem ne_of_isCubeEdge {ι : Type} [Fintype ι] {s s' : ι → Bool} (h : IsCubeEdge s s') :
    s ≠ s' := by
  rintro rfl
  have := h.2
  omega

/-- **The homotopy of a circle is a splitting homotopy**, under the identities of its side. -/
theorem isSplit (h : Q.SideCheck bot circ top x y) :
    IsSplit Q.diff (circleHomotopy Q.X inferInstance bot circ top)
      fun a => a = bot ∨ a = circ ∨ a = top := by
  obtain ⟨e1, e2, hc⟩ := h
  obtain ⟨v1, v2, v3, v4⟩ := hc.hom
  have hbt : bot ≠ top := by
    rintro rfl
    have h1 := e1.2
    have h2 := e2.2
    omega
  have d1 : Q.diff bot circ = cubeSign inferInstance bot circ • Cob3l.homMk (Q.cob bot circ) :=
    cubeEdge_eq (fun s s' => Cob3l.homMk (Q.cob s s')) inferInstance e1
  have d2 : Q.diff circ top = cubeSign inferInstance circ top • Cob3l.homMk (Q.cob circ top) :=
    cubeEdge_eq (fun s s' => Cob3l.homMk (Q.cob s s')) inferInstance e2
  rw [circleHomotopy_eq]
  refine isSplit_capCupMat Q.diff Q.disk (ne_of_isCubeEdge e1) hbt (ne_of_isCubeEdge e2)
    ?_ ?_ ?_ ?_ ?_ ?_
  · rw [d1, zsmul_comp_zsmul, cubeSign_mul_self, one_smul, v1]
  · rw [d2, zsmul_comp_zsmul, cubeSign_mul_self, one_smul, v2]
  · rw [zsmul_comp_zsmul, v3, smul_zero]
  · rw [d1, d2, zsmul_comp_zsmul, zsmul_comp_zsmul, cubeSign_mul_self, cubeSign_mul_self,
      one_smul, one_smul, v4]
  · refine cubeEdge_eq_zero (fun s s' => Cob3l.homMk (Q.cob s s')) inferInstance fun h => ?_
    have h1 := e1.2
    have h2 := e2.2
    have h3 := h.2
    omega
  · refine cubeEdge_eq_zero (fun s s' => Cob3l.homMk (Q.cob s s')) inferInstance fun h => ?_
    have h3 := h.2
    omega

/-- The list of terms of the reduced differential gives its entry. -/
theorem termSum_reducedTerms (hct : circ ≠ top) (a a' : Fin n → Bool) :
    termSum (Q.reducedTerms bot circ top a a') =
      (Q.diff - Q.diff ≫ circleHomotopy Q.X inferInstance bot circ top ≫ Q.diff) a a' := by
  rw [Mat_.sub_apply', circleHomotopy_eq, comp_capCupMat_comp_apply Q.disk hct]
  unfold reducedTerms
  rw [termSum_append, termSum_append, termSum_negTerms, termSum_negTerms, termSum_compTerms,
    termSum_compTerms, termSum_compTerms, termSum_compTerms, termSum_edgeTerms,
    termSum_edgeTerms, termSum_edgeTerms, termSum_edgeTerms, termSum_edgeTerms,
    termSum_diskTerms, termSum_diskTerms]
  abel

/-- The list of terms of the reduced differential of a cube with or without a circle gives its
entry. -/
theorem termSum_optReducedTerms (c : Option ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)))
    (hc : Q.OptSideCheck c x y) (a a' : Fin n → Bool) :
    termSum (Q.optReducedTerms c a a') = (Q.diff - Q.diff ≫ Q.homotopy c ≫ Q.diff) a a' := by
  rcases c with _ | c
  · change termSum (Q.edgeTerms a a') = (Q.diff - Q.diff ≫ 0 ≫ Q.diff) a a'
    rw [Limits.zero_comp, Limits.comp_zero, sub_zero, termSum_edgeTerms]
  · exact Q.termSum_reducedTerms (ne_of_isCubeEdge hc.2.1) a a'

/-- The entries of the identification: the disks from the smoothing at `a` to the smoothing at
`b`, with the sign `ε a`. -/
noncomputable abbrev ident (ε : (Fin n → Bool) → ℤ) (a : Fin n → Bool) (b : Fin n' → Bool) :
    Cob3l.of (Q.X a) ⟶ Cob3l.of (Q'.X b) :=
  ε a • Cob3l.homMk (Cobordism.disks (Q.X a) (Q'.X b))

/-- The entries of the inverse identification: the disks from the smoothing at `b` to the
smoothing at `a`, with the sign `ε a`. -/
noncomputable abbrev identInv (ε : (Fin n → Bool) → ℤ) (b : Fin n' → Bool) (a : Fin n → Bool) :
    Cob3l.of (Q'.X b) ⟶ Cob3l.of (Q.X a) :=
  ε a • Cob3l.homMk (Cobordism.disks (Q'.X b) (Q.X a))

/-- **The identification is an identification**, under its identities. -/
theorem isIdent (h : Q.IdentCheck Q' bot circ top c' τ ε δ) :
    IsIdent (fun a => a = bot ∨ a = circ ∨ a = top) τ (Contracted c') (Q.ident Q' ε)
      (Q.identInv Q' ε) where
  inj := h.1
  mapsTo := fun a ha => (h.2.2 a ha).1
  surj := h.2.1
  hom_inv := fun a ha => by
    obtain ⟨-, -, hε, -, h1, -⟩ := h.2.2 a ha
    have hε' : ε a * ε a = 1 := by rcases hε with h | h <;> rw [h] <;> rfl
    rw [zsmul_comp_zsmul, hε', one_smul, Cob3l.homMk_comp, Cobordism.comp_eq_compSearch, h1,
      Cob3l.homMk_id]
  inv_hom := fun a ha => by
    obtain ⟨-, -, hε, -, -, h2⟩ := h.2.2 a ha
    have hε' : ε a * ε a = 1 := by rcases hε with h | h <;> rw [h] <;> rfl
    rw [zsmul_comp_zsmul, hε', one_smul, Cob3l.homMk_comp, Cobordism.comp_eq_compSearch, h2,
      Cob3l.homMk_id]

/-- **The data of a reduction from the decidable identities.**  For two cubes of smoothings and
cobordisms whose differentials square to zero, the first with a circle at `bot`, `circ`, `top`
and the second with or without a circle, the identities `SideCheck`, `OptSideCheck`,
`IdentCheck` and `CommCheck` make the differentials, the homotopies of the circles and the
identification into the data of a reduction. -/
theorem isReduction (hsq : Q.diff ≫ Q.diff = 0) (hsq' : Q'.diff ≫ Q'.diff = 0)
    (h1 : Q.SideCheck bot circ top x y) (h2 : Q'.OptSideCheck c' x' y')
    (h3 : Q.IdentCheck Q' bot circ top c' τ ε δ) (h4 : Q.CommCheck Q' bot circ top c' τ ε) :
    IsReduction Q.diff (circleHomotopy Q.X inferInstance bot circ top) Q'.diff (Q'.homotopy c')
      (fun a => a = bot ∨ a = circ ∨ a = top) (Contracted c') τ (Q.ident Q' ε)
      (Q.identInv Q' ε) where
  sq := hsq
  sq' := hsq'
  split := Q.isSplit h1
  split' := by
    rcases c' with _ | c
    · exact isSplit_zero _
    · exact Q'.isSplit h2
  ident := Q.isIdent Q' h3
  comm := fun a a' ha ha' => by
    have key := h4 a a' ha ha'
    have e := congrArg termSum key
    rw [termSum_compTerms, termSum_compTerms, termSum_singleton, termSum_singleton,
      Q.termSum_reducedTerms (ne_of_isCubeEdge h1.2.1), Q'.termSum_optReducedTerms c' h2] at e
    exact e

/-- The height of a vertex of the cube, as an integer. -/
abbrev ht {m : ℕ} (s : Fin m → Bool) : ℤ := cubeHeight s

/-- The differential raises heights by one. -/
theorem matShift_diff : MatShift ht ht 1 Q.diff := by
  intro s t hst
  refine cubeEdge_eq_zero (fun s s' => Cob3l.homMk (Q.cob s s')) inferInstance fun h => hst ?_
  change ((cubeHeight t : ℕ) : ℤ) = (cubeHeight s : ℕ) + 1
  rw [h.2]
  push_cast
  rfl

/-- The entries of the differential are homogeneous of the degree of a saddle. -/
theorem matDeg_diff (hd : Q.EdgeDegCheck) : MatDeg Q.X Q.X ht ht 0 Q.diff := by
  intro s t
  by_cases h : IsCubeEdge s t
  · have e : Q.diff s t = cubeSign inferInstance s t • Cob3l.homMk (Q.cob s t) :=
      cubeEdge_eq (fun s s' => Cob3l.homMk (Q.cob s s')) inferInstance h
    have hm := Cob3l.homMk_mem_homogeneous (Q.cob s t)
    rw [hd s t h] at hm
    have e2 : ht s - ht t + 0 = -1 := by
      change ((cubeHeight s : ℕ) : ℤ) - (cubeHeight t : ℕ) + 0 = -1
      rw [h.2]
      push_cast
      ring
    rw [e, e2]
    exact zsmul_mem hm _
  · have e : Q.diff s t = 0 :=
      cubeEdge_eq_zero (fun s s' => Cob3l.homMk (Q.cob s s')) inferInstance h
    rw [e]
    exact zero_mem _

/-- The homotopy of a circle lowers heights by one. -/
theorem matShift_circleHomotopy (e1 : IsCubeEdge bot circ) (e2 : IsCubeEdge circ top) :
    MatShift ht ht (-1) (circleHomotopy Q.X inferInstance bot circ top) := by
  intro s t hst
  refine if_neg fun h => hst ?_
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · change ((cubeHeight t : ℕ) : ℤ) = (cubeHeight s : ℕ) + -1
    rw [e1.2]
    push_cast
    ring
  · change ((cubeHeight t : ℕ) : ℤ) = (cubeHeight s : ℕ) + -1
    rw [e2.2]
    push_cast
    ring

/-- The entries of the homotopy of a circle are homogeneous of the degree of a disk. -/
theorem matDeg_circleHomotopy (h : Q.SideCheck bot circ top x y) (hd : Q.EdgeDegCheck) :
    MatDeg Q.X Q.X ht ht 0 (circleHomotopy Q.X inferInstance bot circ top) := by
  obtain ⟨e1, e2, h1, h2, -⟩ := h
  have d1 : (Cobordism.disks (Q.X circ) (Q.X bot)).degree = 1 := by
    have := congrArg Cobordism.degree h1
    rw [← Cobordism.comp_eq_compSearch, Cobordism.degree_comp, hd _ _ e1,
      Cobordism.degree_id] at this
    omega
  have d2 : (Cobordism.disks (Q.X top) (Q.X circ)).degree = 1 := by
    have := congrArg Cobordism.degree h2
    rw [← Cobordism.comp_eq_compSearch, Cobordism.degree_comp, hd _ _ e2,
      Cobordism.degree_id] at this
    omega
  intro s t
  change (if (s = circ ∧ t = bot) ∨ (s = top ∧ t = circ) then
    cubeSign inferInstance t s • Cob3l.homMk (Cobordism.disks (Q.X s) (Q.X t)) else 0) ∈ _
  split_ifs with hst
  · have hm := Cob3l.homMk_mem_homogeneous (Cobordism.disks (Q.X s) (Q.X t))
    have e : ht s - ht t + 0 = (Cobordism.disks (Q.X s) (Q.X t)).degree := by
      rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [d1]
        change ((cubeHeight s : ℕ) : ℤ) - (cubeHeight t : ℕ) + 0 = 1
        rw [e1.2]
        push_cast
        ring
      · rw [d2]
        change ((cubeHeight s : ℕ) : ℤ) - (cubeHeight t : ℕ) + 0 = 1
        rw [e2.2]
        push_cast
        ring
    rw [e]
    exact zsmul_mem hm _
  · exact zero_mem _

/-- The homotopy of a cube with or without a circle lowers heights by one. -/
theorem matShift_homotopy (c : Option ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)))
    (hc : Q.OptSideCheck c x y) : MatShift ht ht (-1) (Q.homotopy c) := by
  rcases c with _ | c
  · exact MatShift.zero
  · exact Q.matShift_circleHomotopy hc.1 hc.2.1

/-- The entries of the homotopy of a cube with or without a circle are homogeneous. -/
theorem matDeg_homotopy (c : Option ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)))
    (hc : Q.OptSideCheck c x y) (hd : Q.EdgeDegCheck) : MatDeg Q.X Q.X ht ht 0 (Q.homotopy c) := by
  rcases c with _ | c
  · exact MatDeg.zero
  · exact Q.matDeg_circleHomotopy hc hd

/-- The identification raises heights by `δ`. -/
theorem matShift_circleIdent (h : Q.IdentCheck Q' bot circ top c' τ ε δ) :
    MatShift ht ht δ (circleIdent Q.X Q'.X bot circ top τ ε) := by
  intro a b hab
  refine if_neg fun hh => hab ?_
  obtain ⟨ha, rfl⟩ := hh
  exact (h.2.2 a ha).2.1

/-- The inverse identification lowers heights by `δ`. -/
theorem matShift_circleIdentInv (h : Q.IdentCheck Q' bot circ top c' τ ε δ) :
    MatShift ht ht (-δ) (circleIdentInv Q.X Q'.X bot circ top τ ε) := by
  intro b a hab
  refine if_neg fun hh => hab ?_
  obtain ⟨ha, rfl⟩ := hh
  have := (h.2.2 a ha).2.1
  change (cubeHeight a : ℤ) = cubeHeight (τ a) + -δ
  rw [this]
  ring

/-- The entries of the identification are homogeneous of degree `0`. -/
theorem matDeg_circleIdent (h : Q.IdentCheck Q' bot circ top c' τ ε δ) :
    MatDeg Q.X Q'.X ht ht δ (circleIdent Q.X Q'.X bot circ top τ ε) := by
  intro a b
  change (if ¬ (a = bot ∨ a = circ ∨ a = top) ∧ b = τ a then
    ε a • Cob3l.homMk (Cobordism.disks (Q.X a) (Q'.X b)) else 0) ∈ _
  split_ifs with hh
  · obtain ⟨ha, rfl⟩ := hh
    obtain ⟨-, hτ, -, hdeg, -, -⟩ := h.2.2 a ha
    have hm := Cob3l.homMk_mem_homogeneous (Cobordism.disks (Q.X a) (Q'.X (τ a)))
    have e : ht a - ht (τ a) + δ = (Cobordism.disks (Q.X a) (Q'.X (τ a))).degree := by
      rw [hdeg]
      change (cubeHeight a : ℤ) - cubeHeight (τ a) + δ = 0
      rw [hτ]
      ring
    rw [e]
    exact zsmul_mem hm _
  · exact zero_mem _

/-- The entries of the inverse identification are homogeneous of degree `0`. -/
theorem matDeg_circleIdentInv (h : Q.IdentCheck Q' bot circ top c' τ ε δ) :
    MatDeg Q'.X Q.X ht ht (-δ) (circleIdentInv Q.X Q'.X bot circ top τ ε) := by
  intro b a
  change (if ¬ (a = bot ∨ a = circ ∨ a = top) ∧ b = τ a then
    ε a • Cob3l.homMk (Cobordism.disks (Q'.X b) (Q.X a)) else 0) ∈ _
  split_ifs with hh
  · obtain ⟨ha, rfl⟩ := hh
    obtain ⟨-, hτ, -, hdeg, h1, -⟩ := h.2.2 a ha
    have hdeg' : (Cobordism.disks (Q'.X (τ a)) (Q.X a)).degree = 0 := by
      have := congrArg Cobordism.degree h1
      rw [← Cobordism.comp_eq_compSearch, Cobordism.degree_comp, hdeg,
        Cobordism.degree_id] at this
      omega
    have hm := Cob3l.homMk_mem_homogeneous (Cobordism.disks (Q'.X (τ a)) (Q.X a))
    have e : ht (τ a) - ht a + -δ = (Cobordism.disks (Q'.X (τ a)) (Q.X a)).degree := by
      rw [hdeg']
      change (cubeHeight (τ a) : ℤ) - cubeHeight a + -δ = 0
      rw [hτ]
      ring
    rw [e]
    exact zsmul_mem hm _
  · exact zero_mem _

/-- **The chain maps of a reduction from the decidable identities.**  For two cubes of
smoothings and cobordisms whose differentials square to zero, the first with a circle at `bot`,
`circ`, `top` and the second with or without a circle, the decidable identities make
`(1 - h d) ι (1 - d' h')` and its mirror image into mutually inverse homotopy equivalences of
degree `0`. -/
theorem isMatReduction (hsq : Q.diff ≫ Q.diff = 0) (hsq' : Q'.diff ≫ Q'.diff = 0)
    (h1 : Q.SideCheck bot circ top x y) (h2 : Q'.OptSideCheck c' x' y')
    (h3 : Q.IdentCheck Q' bot circ top c' τ ε δ) (h4 : Q.CommCheck Q' bot circ top c' τ ε)
    (h5 : Q.EdgeDegCheck) (h5' : Q'.EdgeDegCheck) :
    IsMatReduction Q.X Q'.X ht ht δ Q.diff (circleHomotopy Q.X inferInstance bot circ top)
      Q'.diff (Q'.homotopy c') (circleIdent Q.X Q'.X bot circ top τ ε)
      (circleIdentInv Q.X Q'.X bot circ top τ ε) := by
  have R := Q.isReduction Q' hsq hsq' h1 h2 h3 h4
  exact
    { comm_hom := R.comm_hom
      comm_inv := R.comm_inv
      hom_inv := R.hom_inv
      inv_hom := R.inv_hom
      shift_hom := MatShift.reducedHom Q.matShift_diff (Q.matShift_circleHomotopy h1.1 h1.2.1)
        Q'.matShift_diff (Q'.matShift_homotopy c' h2) (Q.matShift_circleIdent Q' h3)
      shift_inv := MatShift.reducedHom Q'.matShift_diff (Q'.matShift_homotopy c' h2)
        Q.matShift_diff (Q.matShift_circleHomotopy h1.1 h1.2.1) (Q.matShift_circleIdentInv Q' h3)
      deg_hom := MatDeg.reducedHom (Q.matDeg_diff h5) (Q.matDeg_circleHomotopy h1 h5)
        (Q'.matDeg_diff h5') (Q'.matDeg_homotopy c' h2 h5') (Q.matDeg_circleIdent Q' h3)
      deg_inv := MatDeg.reducedHom (Q'.matDeg_diff h5') (Q'.matDeg_homotopy c' h2 h5')
        (Q.matDeg_diff h5) (Q.matDeg_circleHomotopy h1 h5) (Q.matDeg_circleIdentInv Q' h3) }

end Sound

end CobCube

end BarNatan

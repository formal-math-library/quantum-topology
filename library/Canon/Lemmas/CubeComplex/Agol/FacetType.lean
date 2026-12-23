/-
The facets of one colour of an assembly and their types.
-/
import Canon.Lemmas.CubeComplex.Agol.Assembly

/-!
# Facets and their types

In an assembly glued down to colour `j + 1`, a facet of colour `j` consists of the blocks of one
component next to one hyperplane whose wall has colour `j` there. The type of a facet records
its hyperplane and, over each of its vertices, the class of the colouring below the wall. Facets
through blocks with the same class over one vertex, or over the two ends of one edge, have the
same, or opposite, types. So the fibres over opposite types are equally large, by balance.
-/

open MulAction

universe u

namespace CubeComplex.Agol

variable {G V P W : Type u} [Group G] [MulAction G V] [MulAction G P] [MulAction G W]
  {D : GluingSetting G V P W} {n j : ℕ} {S : Type u} [MulAction G S]

variable (D) in
/-- The vertex across `p` from a vertex next to it; the vertex itself when there is none. -/
noncomputable def GluingSetting.flipVertex (p : P) (v : V) : V :=
  open scoped Classical in if h : ∃ w, D.X.Step v p w then h.choose else v

theorem GluingSetting.flipVertex_eq {p : P} {v w : V} (h : D.X.Step v p w) :
    D.flipVertex p v = w := by
  have hex : ∃ w, D.X.Step v p w := ⟨w, h⟩
  rw [GluingSetting.flipVertex, dif_pos hex]
  exact hex.choose_spec.right_unique h

theorem GluingSetting.flipVertex_of_not {p : P} {v : V} (h : ¬∃ w, D.X.Step v p w) :
    D.flipVertex p v = v :=
  dif_neg h

theorem GluingSetting.flipVertex_involutive (p : P) : Function.Involutive (D.flipVertex p) := by
  intro v
  by_cases h : ∃ w, D.X.Step v p w
  · obtain ⟨w, hw⟩ := h
    rw [GluingSetting.flipVertex_eq hw, GluingSetting.flipVertex_eq hw.symm]
  · rw [GluingSetting.flipVertex_of_not h, GluingSetting.flipVertex_of_not h]

theorem GluingSetting.flipVertex_smul (g : G) (p : P) (v : V) :
    D.flipVertex (g • p) (g • v) = g • D.flipVertex p v := by
  by_cases h : ∃ w, D.X.Step v p w
  · obtain ⟨w, hw⟩ := h
    rw [GluingSetting.flipVertex_eq hw, GluingSetting.flipVertex_eq (D.smul_step g hw)]
  · rw [GluingSetting.flipVertex_of_not h, GluingSetting.flipVertex_of_not]
    rintro ⟨w, hw⟩
    exact h ⟨g⁻¹ • w, by simpa using D.smul_step g⁻¹ hw⟩

variable (D) in
/-- Either the identity or the flip across `p`, as `b` says. -/
noncomputable def GluingSetting.sideMove (b : Bool) (p : P) : V → V :=
  if b then D.flipVertex p else id

theorem GluingSetting.sideMove_involutive (b : Bool) (p : P) :
    Function.Involutive (D.sideMove b p) := by
  cases b
  · exact fun _ => rfl
  · exact D.flipVertex_involutive p

theorem GluingSetting.sideMove_step (b : Bool) {p q : P} {v v' : V} (hv : D.NextTo v p)
    (h : D.X.Step v q v') (hpq : D.X.Crosses p q) :
    D.X.Step (D.sideMove b p v) q (D.sideMove b p v') ∧ D.NextTo (D.sideMove b p v) p := by
  obtain ⟨w, hw⟩ := hv
  cases b
  · exact ⟨h, w, hw⟩
  · obtain ⟨x, hx, hxv⟩ := HalfspaceSystem.exists_step_square hw.symm h hpq
    simp only [GluingSetting.sideMove, if_true, GluingSetting.flipVertex_eq hw,
      GluingSetting.flipVertex_eq hxv.symm]
    exact ⟨hx, v, hw.symm⟩

/-- A type of facets: a hyperplane with classes of colourings over vertices next to it. -/
@[ext]
structure FacetType (V P W : Type u) (n : ℕ) where
  /-- The hyperplane. -/
  plane : P
  /-- The vertices with their classes of colourings. -/
  sample : Set (V × Set (W → Fin n))

instance facetTypeMulAction : MulAction G (FacetType V P W n) where
  smul g t := ⟨g • t.plane,
    (fun x : V × Set (W → Fin n) => (g • x.1, {c | (fun U => c (g • U)) ∈ x.2})) '' t.sample⟩
  one_smul t := by
    refine FacetType.ext (one_smul G t.plane) ?_
    change _ '' t.sample = t.sample
    exact (Set.image_congr fun x _ => Prod.ext (one_smul G x.1)
      (Set.ext fun c => by simp)).trans (Set.image_id' _)
  mul_smul g h t := by
    refine FacetType.ext (mul_smul g h t.plane) ?_
    change _ '' t.sample = _ '' (_ '' t.sample)
    simp [Set.image_image, mul_smul]

namespace Assembly

variable (A : Assembly D n (j + 1) S)

/-- A block with a hyperplane next to it whose wall has colour `j` there. -/
abbrev FacetElem : Type u :=
  {e : S × P // D.NextTo (A.proj e.1) e.2 ∧ (A.col e.1 (D.wall e.2) : ℕ) = j}

instance facetElemMulAction : MulAction G A.FacetElem where
  smul g e := ⟨(g • e.1.1, g • e.1.2), by
    rw [A.proj_smul]
    exact D.nextTo_smul g e.2.1, by
    rw [D.wall_smul, A.col_smul]
    exact e.2.2⟩
  one_smul e := Subtype.ext (one_smul G e.1)
  mul_smul g h e := Subtype.ext (mul_smul g h e.1)

/-- Two such pairs form one facet when the hyperplane is the same and the blocks are joined. -/
def facetSetoid : Setoid A.FacetElem where
  r e e' := e.1.2 = e'.1.2 ∧ A.Joined e.1.1 e'.1.1
  iseqv :=
    ⟨fun _ => ⟨rfl, A.joined_equivalence.refl _⟩,
      fun h => ⟨h.1.symm, A.joined_equivalence.symm h.2⟩,
      fun h h' => ⟨h.1.trans h'.1, A.joined_equivalence.trans h.2 h'.2⟩⟩

/-- A facet of colour `j`. -/
def Facet : Type u :=
  Quotient A.facetSetoid

/-- The facet through a block and a hyperplane. -/
def facetOf (e : A.FacetElem) : A.Facet :=
  Quotient.mk _ e

theorem facetOf_eq_iff {e e' : A.FacetElem} :
    A.facetOf e = A.facetOf e' ↔ e.1.2 = e'.1.2 ∧ A.Joined e.1.1 e'.1.1 :=
  Quotient.eq

theorem facetOf_surjective : Function.Surjective A.facetOf :=
  Quotient.mk_surjective

instance facetMulAction : MulAction G A.Facet where
  smul g := Quotient.map (g • ·) fun _ _ h =>
    ⟨congrArg (g • ·) h.1, A.joined_smul g h.2⟩
  one_smul := Quotient.ind fun e => congrArg (Quotient.mk _) (one_smul G e)
  mul_smul g h := Quotient.ind fun e => congrArg (Quotient.mk _) (mul_smul g h e)

theorem smul_facetOf (g : G) (e : A.FacetElem) : g • A.facetOf e = A.facetOf (g • e) :=
  rfl

/-- An element fixes a facet exactly when it fixes the hyperplane and the component. -/
theorem smul_facetOf_eq_iff (g : G) (e : A.FacetElem) :
    g • A.facetOf e = A.facetOf e ↔ g • e.1.2 = e.1.2 ∧ g ∈ A.compStab e.1.1 := by
  rw [A.smul_facetOf, A.facetOf_eq_iff, A.mem_compStab]
  exact and_congr_right fun _ => ⟨A.joined_equivalence.symm, A.joined_equivalence.symm⟩

/-- A facet has at most one block over each vertex. -/
theorem elem_eq_of_facetOf_eq {e e' : A.FacetElem} (h : A.facetOf e = A.facetOf e')
    (hproj : A.proj e.1.1 = A.proj e'.1.1) : e = e' :=
  Subtype.ext <| Prod.ext ((A.facetOf_eq_iff.1 h).2.eq_of_proj_eq hproj) (A.facetOf_eq_iff.1 h).1

/-- The class of the colouring of a facet element below its wall. -/
def classAt (e : A.FacetElem) : Set (W → Fin n) :=
  {c | LowerAgree D.Γ (D.wall e.1.2) (A.col e.1.1) c}

theorem classAt_eq_iff {e : A.FacetElem} {c : W → Fin n} :
    A.classAt e = {d | LowerAgree D.Γ (D.wall e.1.2) c d} ↔
      LowerAgree D.Γ (D.wall e.1.2) (A.col e.1.1) c := by
  refine ⟨fun h => ?_, fun h => Set.ext fun d => ⟨(h.symm D.Γ).trans D.Γ, h.trans D.Γ⟩⟩
  exact (Set.ext_iff.1 h c).2 ((lowerAgree_equivalence D.Γ _).refl c)

/-- The type of a facet. -/
noncomputable def facetType (φ : A.Facet) : FacetType V P W n :=
  Quotient.lift
    (fun e : A.FacetElem => (⟨e.1.2, {x | ∃ e', A.facetOf e' = A.facetOf e ∧
      x = (A.proj e'.1.1, A.classAt e')}⟩ : FacetType V P W n))
    (fun e e' h => by
      have := A.facetOf_eq_iff.2 h
      exact FacetType.ext h.1 (by simp only [this]))
    φ

theorem facetType_facetOf (e : A.FacetElem) : A.facetType (A.facetOf e) =
    ⟨e.1.2, {x | ∃ e', A.facetOf e' = A.facetOf e ∧ x = (A.proj e'.1.1, A.classAt e')}⟩ :=
  rfl

variable (D) in
/-- The opposite type. -/
noncomputable def flipType (t : FacetType V P W n) : FacetType V P W n :=
  ⟨t.plane, Prod.map (D.flipVertex t.plane) id '' t.sample⟩

theorem flipType_involutive : Function.Involutive (flipType (n := n) D) := by
  intro t
  refine FacetType.ext rfl ?_
  simp only [flipType, Set.image_image]
  refine (Set.image_congr (g := id) fun x _ => ?_).trans (Set.image_id _)
  exact Prod.ext (GluingSetting.flipVertex_involutive _ x.1) rfl

theorem flipType_smul (g : G) (t : FacetType V P W n) :
    flipType D (g • t) = g • flipType D t := by
  refine FacetType.ext rfl ?_
  change _ '' (_ '' t.sample) = _ '' (_ '' t.sample)
  simp only [Set.image_image]
  refine Set.image_congr fun x _ => ?_
  exact Prod.ext (GluingSetting.flipVertex_smul g _ _) rfl

theorem classAt_smul (g : G) (e : A.FacetElem) :
    A.classAt (g • e) = {c : W → Fin n | (fun U => c (g • U)) ∈ A.classAt e} := by
  ext c
  change LowerAgree D.Γ (D.wall (g • e.1.2)) (A.col (g • e.1.1)) c ↔
    LowerAgree D.Γ (D.wall e.1.2) (A.col e.1.1) (c ∘ D.wallIso g)
  rw [D.wall_smul, show A.col e.1.1 = A.col (g • e.1.1) ∘ D.wallIso g from
    funext fun U => (A.col_smul g e.1.1 U).symm, lowerAgree_comp_iff]
  rfl

theorem facetType_smul (g : G) (φ : A.Facet) :
    A.facetType (g • φ) = g • A.facetType φ := by
  obtain ⟨e, rfl⟩ := A.facetOf_surjective φ
  refine FacetType.ext rfl ?_
  rw [A.smul_facetOf, A.facetType_facetOf, A.facetType_facetOf]
  change _ = (fun x : V × Set (W → Fin n) => (g • x.1, {c : W → Fin n | (fun U => c (g • U)) ∈ x.2})) '' _
  ext x
  refine ⟨fun ⟨e', he', hx⟩ => ?_, ?_⟩
  · refine ⟨_, ⟨g⁻¹ • e', ?_, rfl⟩, ?_⟩
    · rw [← A.smul_facetOf, he', ← A.smul_facetOf, inv_smul_smul]
    · rw [hx]
      refine Prod.ext ?_ ?_
      · change g • A.proj (g⁻¹ • e'.1.1) = A.proj e'.1.1
        rw [← A.proj_smul, smul_inv_smul]
      · exact (A.classAt_smul g (g⁻¹ • e')).symm.trans (by rw [smul_inv_smul])
  · rintro ⟨_, ⟨e', he', rfl⟩, rfl⟩
    refine ⟨g • e', ?_, ?_⟩
    · rw [← A.smul_facetOf, he', A.smul_facetOf]
    · exact Prod.ext (A.proj_smul g _).symm (A.classAt_smul g e').symm

/-- A facet is followed, on the same or the opposite side, by the facet through any block with
the same class. -/
theorem exists_parallel {b : Bool} {p : P} {s t s' : S} {l : List P} (hl : A.IsPath s l t)
    (hcr : ∀ q ∈ l, D.X.Crosses p q) (hs : D.NextTo (A.proj s) p)
    (hj : (A.col s (D.wall p) : ℕ) = j) (hproj : A.proj s' = D.sideMove b p (A.proj s))
    (hag : LowerAgree D.Γ (D.wall p) (A.col s) (A.col s')) :
    ∃ t', A.Joined s' t' ∧ A.proj t' = D.sideMove b p (A.proj t) ∧
      LowerAgree D.Γ (D.wall p) (A.col t) (A.col t') := by
  induction hl generalizing s' with
  | nil => exact ⟨s', A.joined_equivalence.refl s', hproj, hag⟩
  | @cons r s t q l hrs _ ih =>
    have hpq := hcr q List.mem_cons_self
    obtain ⟨hstep, hnext⟩ := GluingSetting.sideMove_step b hs (A.step hrs) hpq
    rw [← hproj] at hstep hnext
    have hadj : D.Γ.Adj (D.wall p) (D.wall q) :=
      D.adj_of_nextTo hs (A.nextTo_of_next hrs) hpq.ne
    have hle : j + 1 ≤ (A.col s' (D.wall q) : ℕ) := by
      by_contra hcon
      have hne := A.col_ne s' hadj
      have hj' : (A.col s' (D.wall p) : ℕ) = j := by rw [← hag.apply_eq]; exact hj
      have hlt : A.col s' (D.wall q) < A.col s' (D.wall p) := Fin.lt_def.2 <| by
        have := Fin.val_ne_of_ne hne
        omega
      have h₁ := Fin.lt_def.1 ((hag.lt_iff D.Γ hadj).2 hlt)
      have h₂ := A.le_col_of_next hrs
      omega
    obtain ⟨u, hu⟩ := (A.next_iff s' q).2 ⟨⟨_, hstep⟩, hle⟩
    have hu' : A.proj u = D.sideMove b p (A.proj s) := (A.step hu).right_unique hstep
    have hlow : ∀ {a : S}, (A.col a (D.wall p) : ℕ) = j →
        j + 1 ≤ (A.col a (D.wall q) : ℕ) → A.col a (D.wall p) < A.col a (D.wall q) :=
      fun h₁ h₂ => Fin.lt_def.2 (by omega)
    have hag₁ := (A.agree hrs).of_adj D.Γ hadj.symm (hlow hj (A.le_col_of_next hrs))
    have hag₂ := (A.agree hu).of_adj D.Γ hadj.symm
      (hlow (hag.apply_eq ▸ hj) hle)
    obtain ⟨w, hw⟩ := hs
    obtain ⟨x, hx, -⟩ := HalfspaceSystem.exists_step_square (A.step hrs).symm hw hpq.symm
    obtain ⟨t', ht', h₁, h₂⟩ := ih (fun q hq => hcr q (List.mem_cons_of_mem _ hq)) ⟨x, hx⟩
      (hag₁.apply_eq ▸ hj) hu' ((hag₁.symm D.Γ).trans D.Γ (hag.trans D.Γ hag₂))
    refine ⟨t', A.joined_equivalence.trans ⟨[q], ?_⟩ ht', h₁, h₂⟩
    exact HalfspaceSystem.LiftSystem.IsPath.cons hu (HalfspaceSystem.LiftSystem.IsPath.nil u)

/-- The two ways of moving a type. -/
noncomputable def moveType (b : Bool) (t : FacetType V P W n) : FacetType V P W n :=
  ⟨t.plane, Prod.map (D.sideMove b t.plane) id '' t.sample⟩

theorem moveType_false (t : FacetType V P W n) : moveType (D := D) false t = t :=
  FacetType.ext rfl (by simp [moveType, GluingSetting.sideMove])

theorem moveType_true (t : FacetType V P W n) : moveType (D := D) true t = flipType D t :=
  rfl

/-- Blocks with the same class over one vertex, or across one edge, lie in facets of the same,
or opposite, type. -/
theorem facetType_eq_moveType (b : Bool) {e e' : A.FacetElem} (hp : e'.1.2 = e.1.2)
    (hproj : A.proj e'.1.1 = D.sideMove b e.1.2 (A.proj e.1.1))
    (hag : LowerAgree D.Γ (D.wall e.1.2) (A.col e.1.1) (A.col e'.1.1)) :
    A.facetType (A.facetOf e') = moveType (D := D) b (A.facetType (A.facetOf e)) := by
  have key : ∀ {e e' : A.FacetElem}, e'.1.2 = e.1.2 →
      A.proj e'.1.1 = D.sideMove b e.1.2 (A.proj e.1.1) →
      LowerAgree D.Γ (D.wall e.1.2) (A.col e.1.1) (A.col e'.1.1) →
      ∀ a : A.FacetElem, A.facetOf a = A.facetOf e → ∃ a', A.facetOf a' = A.facetOf e' ∧
        A.proj a'.1.1 = D.sideMove b e.1.2 (A.proj a.1.1) ∧ A.classAt a' = A.classAt a := by
    intro e e' hp hproj hag a ha
    obtain ⟨hap, haj⟩ := A.facetOf_eq_iff.1 ha.symm
    obtain ⟨l, hl, -, hcr⟩ := A.exists_path_crosses e.2.1 (by rw [e.2.2]; omega)
      (hap ▸ a.2.1) haj
    obtain ⟨t', ht', h₁, h₂⟩ := A.exists_parallel hl hcr e.2.1 e.2.2 hproj hag
    obtain ⟨w, hw⟩ : D.NextTo (A.proj a.1.1) e.1.2 := hap ▸ a.2.1
    have hnext : D.NextTo (A.proj t') e.1.2 := by
      rw [h₁]
      cases b
      · exact ⟨w, hw⟩
      · simp only [GluingSetting.sideMove, if_true, GluingSetting.flipVertex_eq hw]
        exact ⟨_, hw.symm⟩
    have hcol : (A.col t' (D.wall e.1.2) : ℕ) = j := by
      rw [← h₂.apply_eq, hap]; exact a.2.2
    refine ⟨⟨(t', e.1.2), hnext, hcol⟩, A.facetOf_eq_iff.2 ⟨hp.symm,
      A.joined_equivalence.symm ht'⟩, h₁, Set.ext fun c => ?_⟩
    change LowerAgree D.Γ (D.wall e.1.2) (A.col t') c ↔
      LowerAgree D.Γ (D.wall a.1.2) (A.col a.1.1) c
    rw [← hap]
    exact ⟨h₂.trans D.Γ, (h₂.symm D.Γ).trans D.Γ⟩
  refine FacetType.ext hp (Set.ext fun x => ?_)
  simp only [A.facetType_facetOf, moveType, Set.mem_image]
  constructor
  · rintro ⟨a', ha', rfl⟩
    obtain ⟨a, ha, h₁, h₂⟩ := key hp.symm
      (by rw [hp, hproj, GluingSetting.sideMove_involutive]) (hp.symm ▸ hag.symm D.Γ) a' ha'
    refine ⟨_, ⟨a, ha, rfl⟩, Prod.ext ?_ h₂⟩
    change D.sideMove b e.1.2 (A.proj a.1.1) = _
    rw [h₁, hp, GluingSetting.sideMove_involutive]
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    obtain ⟨a', ha', h₁, h₂⟩ := key hp hproj hag a ha
    exact ⟨a', ha', Prod.ext h₁.symm h₂.symm⟩

/-- A facet of the moved type has a block over the moved vertex with the same class. -/
theorem exists_elem_of_facetType_eq (b : Bool) {e : A.FacetElem} {φ : A.Facet}
    (h : A.facetType φ = moveType (D := D) b (A.facetType (A.facetOf e))) :
    ∃ e', A.facetOf e' = φ ∧ e'.1.2 = e.1.2 ∧
      A.proj e'.1.1 = D.sideMove b e.1.2 (A.proj e.1.1) ∧
      LowerAgree D.Γ (D.wall e.1.2) (A.col e.1.1) (A.col e'.1.1) := by
  obtain ⟨a, rfl⟩ := A.facetOf_surjective φ
  have hp : a.1.2 = e.1.2 := congrArg FacetType.plane h
  have hmem : (D.sideMove b e.1.2 (A.proj e.1.1), A.classAt e) ∈
      (A.facetType (A.facetOf a)).sample := by
    rw [h]
    exact ⟨(A.proj e.1.1, A.classAt e), ⟨e, rfl, rfl⟩, rfl⟩
  obtain ⟨e', he', hx⟩ := hmem
  obtain ⟨hx₁, hx₂⟩ := Prod.ext_iff.1 hx
  have hp' : e'.1.2 = e.1.2 := (A.facetOf_eq_iff.1 he').1.trans hp
  refine ⟨e', he', hp', hx₁.symm, ?_⟩
  have : A.classAt e = {d | LowerAgree D.Γ (D.wall e.1.2) (A.col e'.1.1) d} := by
    rw [← hp']; exact hx₂
  exact A.classAt_eq_iff.1 this

/-- The facets of a moved type correspond to the blocks over one vertex with one class. -/
theorem nat_card_facetType_eq (b : Bool) (e : A.FacetElem) :
    Finite {φ // A.facetType φ = moveType (D := D) b (A.facetType (A.facetOf e))} ∧
      Nat.card {φ // A.facetType φ = moveType (D := D) b (A.facetType (A.facetOf e))} =
        Nat.card {s // A.proj s = D.sideMove b e.1.2 (A.proj e.1.1) ∧
          LowerAgree D.Γ (D.wall e.1.2) (A.col e.1.1) (A.col s)} := by
  obtain ⟨w, hw⟩ := e.2.1
  let p := e.1.2
  have helem : ∀ s : S, A.proj s = D.sideMove b p (A.proj e.1.1) →
      LowerAgree D.Γ (D.wall p) (A.col e.1.1) (A.col s) →
      D.NextTo (A.proj s) p ∧ (A.col s (D.wall p) : ℕ) = j := by
    intro s hs hag
    refine ⟨?_, by rw [← hag.apply_eq]; exact e.2.2⟩
    rw [hs]
    cases b
    · exact ⟨w, hw⟩
    · simp only [GluingSetting.sideMove, if_true, p, GluingSetting.flipVertex_eq hw]
      exact ⟨_, hw.symm⟩
  let f : {s // A.proj s = D.sideMove b p (A.proj e.1.1) ∧
      LowerAgree D.Γ (D.wall p) (A.col e.1.1) (A.col s)} →
      {φ // A.facetType φ = moveType (D := D) b (A.facetType (A.facetOf e))} :=
    fun s => ⟨A.facetOf ⟨(s.1, p), helem s.1 s.2.1 s.2.2⟩,
      A.facetType_eq_moveType b rfl s.2.1 s.2.2⟩
  have hf : Function.Bijective f := by
    refine ⟨fun s s' h => Subtype.ext ?_, fun φ => ?_⟩
    · exact congrArg (fun a : A.FacetElem => a.1.1)
        (A.elem_eq_of_facetOf_eq (Subtype.ext_iff.1 h) (s.2.1.trans s'.2.1.symm))
    · obtain ⟨e', he', hp', h₁, h₂⟩ := A.exists_elem_of_facetType_eq b φ.2
      refine ⟨⟨e'.1.1, h₁, h₂⟩, Subtype.ext (Eq.trans ?_ he')⟩
      exact congrArg A.facetOf (Subtype.ext (Prod.ext rfl hp'.symm))
  refine ⟨?_, (Nat.card_eq_of_bijective f hf).symm⟩
  have : Finite {s // A.proj s = D.sideMove b p (A.proj e.1.1) ∧
      LowerAgree D.Γ (D.wall p) (A.col e.1.1) (A.col s)} :=
    ((A.finite_fibre _).subset fun _ hs => hs.1).to_subtype
  exact Finite.of_surjective f hf.2

theorem finite_facetType (t : FacetType V P W n) : {φ | A.facetType φ = t}.Finite := by
  rcases Set.eq_empty_or_nonempty {φ | A.facetType φ = t} with h | ⟨φ, rfl⟩
  · simp [h]
  obtain ⟨e, rfl⟩ := A.facetOf_surjective φ
  have := (A.nat_card_facetType_eq false e).1
  rw [moveType_false] at this
  exact Set.finite_coe_iff.1 this

/-- Opposite types have equally many facets. -/
theorem nat_card_facetType_flip (t : FacetType V P W n) :
    Nat.card {φ // A.facetType φ = t} = Nat.card {φ // A.facetType φ = flipType D t} := by
  have key : ∀ e : A.FacetElem,
      Nat.card {φ // A.facetType φ = A.facetType (A.facetOf e)} =
        Nat.card {φ // A.facetType φ = flipType D (A.facetType (A.facetOf e))} := by
    intro e
    obtain ⟨w, hw⟩ := e.2.1
    have h₀ := (A.nat_card_facetType_eq false e).2
    have h₁ := (A.nat_card_facetType_eq true e).2
    rw [moveType_false] at h₀
    simp only [moveType_true] at h₁
    rw [h₀, h₁]
    simp only [GluingSetting.sideMove, Bool.false_eq_true, if_false, if_true, id_eq,
      GluingSetting.flipVertex_eq hw]
    exact A.balanced hw _ (by rw [e.2.2]; omega)
  rcases isEmpty_or_nonempty {φ // A.facetType φ = t} with h₀ | ⟨⟨φ, rfl⟩⟩
  · rcases isEmpty_or_nonempty {φ // A.facetType φ = flipType D t} with h₁ | ⟨⟨φ, hφ⟩⟩
    · simp
    obtain ⟨e, rfl⟩ := A.facetOf_surjective φ
    have := key e
    rw [hφ, flipType_involutive] at this
    exact this.symm
  · obtain ⟨e, rfl⟩ := A.facetOf_surjective φ
    exact key e

end Assembly

end CubeComplex.Agol

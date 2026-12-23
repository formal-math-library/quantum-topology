/-
Local relations over the integers: the even combinations of fields.
-/
import Canon.BlobComplex.DisjointUnion
import Canon.Lemmas.BlobComplex.Maps

/-!
# The even combinations of fields

Take the system of fields with exactly one field on every manifold, the maps to a point, and the
integers as coefficients.  The combinations with even coefficients are a local relation.  On the
disjoint union of two balls, twice the field is even on each of the two balls, so that it is
allowed for the two balls as blobs, when a label is asked to restrict to a local relation on
every innermost blob.  But it is no sum of products of an even combination on the first ball and
one on the second, since those are multiples of four.  So over the integers the two ways of
labelling innermost blobs differ.

## Main results

* `ComplementaryLemmas.EvenRelations.evenRelations`: the even combinations of fields.
* `ComplementaryLemmas.EvenRelations.mem_gluedBlobLabels`: twice the field labels the two balls.
* `ComplementaryLemmas.EvenRelations.two_smul_notMem_products`: it is no sum of products of relations.
-/

open Set BlobComplex BlobComplex.FieldsSanity BlobComplex.SystemOfFields
  BlobComplex.SystemOfFields.LocalRelations

noncomputable section

namespace ComplementaryLemmas.EvenRelations

variable (n : ℕ)

/-- The system of fields with one field on every manifold of dimension at most `n + 1`: the maps
to a point. -/
abbrev pointFields : SystemOfFields (n + 1) :=
  maps (n + 1) Unit

variable {n}

instance {k : ℕ} (X : Manifold k) : Subsingleton ((pointFields n).Field X) :=
  ⟨fun _ _ => MapField.ext fun _ => rfl⟩

/-- The field on a manifold of dimension at most `n + 1`. -/
def theField {k : ℕ} (X : Manifold k) (hk : k ≤ n + 1) : (pointFields n).Field X :=
  ⟨ContinuousMap.const X (), hk⟩

/-- The combinations of fields all of whose coefficients are multiples of `m`. -/
def multiples (m : ℤ) {k : ℕ} (X : Manifold k) : Submodule ℤ ((pointFields n).LinearFields ℤ X) :=
  LinearMap.range (LinearMap.lsmul ℤ ((pointFields n).LinearFields ℤ X) m)

theorem smul_mem_multiples (m : ℤ) {k : ℕ} {X : Manifold k}
    (x : (pointFields n).LinearFields ℤ X) : m • x ∈ multiples m X :=
  ⟨x, rfl⟩

/-- Linear maps preserve the multiples. -/
theorem map_mem_multiples {m : ℤ} {k l : ℕ} {X : Manifold k} {Y : Manifold l}
    (φ : (pointFields n).LinearFields ℤ X →ₗ[ℤ] (pointFields n).LinearFields ℤ Y)
    {x : (pointFields n).LinearFields ℤ X} (hx : x ∈ multiples m X) : φ x ∈ multiples m Y := by
  obtain ⟨x, rfl⟩ := hx
  exact ⟨φ x, (map_smul φ m x).symm⟩

/-- Every combination has every boundary value, as there is only one. -/
theorem mem_withBoundary (X : Manifold (n + 1)) (c : (pointFields n).Field X.boundary)
    (x : (pointFields n).LinearFields ℤ X) : x ∈ (pointFields n).withBoundary ℤ X c :=
  (Finsupp.mem_supported ℤ x).2 fun _ _ => Subsingleton.elim _ _

/-- The **even combinations of fields**, a local relation for the maps to a point with integer
coefficients. -/
def evenRelations : (pointFields n).LocalRelations ℤ where
  rel B _ _ := multiples 2 B
  rel_le B _ b x _ := mem_withBoundary B b x
  map_rel B B' _ _ f b := by
    refine le_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact map_mem_multiples _ hx
    · refine ⟨(pointFields n).mapLinear ℤ f.symm x, map_mem_multiples _ hx, ?_⟩
      exact (Finsupp.mapDomain_comp (f := (pointFields n).map f.symm)
        (g := (pointFields n).map f)).symm.trans ((congrArg (Finsupp.mapDomain · x)
          (Subsingleton.elim _ _)).trans Finsupp.mapDomain_id)
  sub_mem_of_extendedIsotopic B _ x y _ := by
    obtain rfl := Subsingleton.elim x y
    rw [sub_self]
    exact zero_mem _
  ideal {_ _ Q} _ _ h _ _ r hu :=
    Submodule.mem_iSup_of_mem (theField Q.boundary (Nat.le_succ n))
      (map_mem_multiples ((pointFields n).glueLinear ℤ h ∘ₗ (pointFields n).withField ℤ r) hu)

/-- An even combination restricts to an even combination on every ball component. -/
theorem mem_restrictionMem {P R Z : Manifold (n + 1)} (hP : P.IsBall) (e : P.sum R ≃ₜ Z)
    {x : (pointFields n).LinearFields ℤ Z} (hx : x ∈ multiples 2 Z) :
    x ∈ (pointFields n).restrictionMem ℤ evenRelations.rel hP e :=
  (Submodule.mem_iInf _).2 fun r => Submodule.mem_iSup_of_mem (theField P.boundary (Nat.le_succ n))
    (map_mem_multiples ((pointFields n).slice ℤ r ∘ₗ (pointFields n).mapLinear ℤ e.symm) hx)

/-- The first of the two balls, as a blob of their disjoint union. -/
abbrev firstBlob (P Q : Manifold (n + 1)) : GluedBlob (P.sum Q) :=
  parametrisations (P := P) (M := P.sum Q) fun p => Sum.inl p

/-- The second of the two balls, as a blob of their disjoint union. -/
abbrev secondBlob (P Q : Manifold (n + 1)) : GluedBlob (P.sum Q) :=
  parametrisations (P := Q) (M := P.sum Q) fun q => Sum.inr q

/-- **Twice the field labels the two balls**: every even combination on the disjoint union of two
balls is allowed for the two balls as blobs. -/
theorem mem_gluedBlobLabels {P Q : Manifold (n + 1)} (hP : P.IsBall) (hQ : Q.IsBall)
    (c : (pointFields n).Field (P.sum Q).boundary) {x : (pointFields n).LinearFields ℤ (P.sum Q)}
    (hx : x ∈ multiples 2 (P.sum Q)) :
    x ∈ evenRelations.gluedBlobLabels (P.sum Q) c ![firstBlob P Q, secondBlob P Q] := by
  have hid : ∀ {k : ℕ} (X : Manifold k) (y : (pointFields n).LinearFields ℤ X),
      (pointFields n).glueLinear ℤ (.homeo (Homeomorph.refl X)) y = y := fun X y =>
    (Finsupp.lhom_ext fun a b => by
      simp [SystemOfFields.glueLinear, SystemOfFields.glueAlong_refl] :
      (pointFields n).glueLinear ℤ (.homeo (Homeomorph.refl X)) = LinearMap.id) ▸ rfl
  have hfirst : IsGluedBlobAt (.homeo (Homeomorph.refl (P.sum Q))) (firstBlob P Q)
      (.homeo (Homeomorph.refl (P.sum Q))) (.homeo (Homeomorph.refl (P.sum Q)))
      (Homeomorph.refl (P.sum Q)) := ⟨.here _, hP, rfl⟩
  have hsecond : IsGluedBlobAt (.homeo (Homeomorph.refl (P.sum Q))) (secondBlob P Q)
      (.homeo (Homeomorph.refl (P.sum Q))) (.homeo (Homeomorph.refl (P.sum Q)))
      (Manifold.swap Q P) := ⟨.here _, hQ, rfl⟩
  refine Submodule.subset_span ⟨mem_withBoundary _ c x, ?_, P.sum Q,
    .homeo (Homeomorph.refl (P.sum Q)), x, fun i => ?_, fun _ _ => rfl, (hid _ x).symm,
    fun i _ => ?_⟩
  · have hne : firstBlob P Q ≠ secondBlob P Q := fun h => by
      obtain ⟨p, -⟩ := hP.exists_notMem_boundary
      have hp : (Sum.inl p : P.sum Q) ∈ blobSupport (secondBlob P Q) :=
        h ▸ hfirst.blobSupport_eq.symm.subset (mem_range_self p)
      obtain ⟨q, hq⟩ := hsecond.blobSupport_eq.subset hp
      exact Sum.inr_ne_inl hq
    intro i j hij
    fin_cases i <;> fin_cases j
    exacts [rfl, absurd hij hne, absurd hij.symm hne, rfl]
  · fin_cases i
    exacts [⟨_, _, _, _, _, _, hfirst⟩, ⟨_, _, _, _, _, _, hsecond⟩]
  · fin_cases i
    exacts [⟨_, _, _, _, _, _, hP, hfirst, mem_restrictionMem hP _ ((hid _ x).symm ▸ hx)⟩,
      ⟨_, _, _, _, _, _, hQ, hsecond, mem_restrictionMem hQ _ ((hid _ x).symm ▸ hx)⟩]

/-- Products of even combinations are multiples of four. -/
theorem products_le {P Q : Manifold (n + 1)} (hP : P.IsBall) (hQ : Q.IsBall)
    (b : (pointFields n).Field P.boundary) (b' : (pointFields n).Field Q.boundary) :
    Submodule.map₂ (pairFields P Q) (evenRelations.rel P hP b) (evenRelations.rel Q hQ b') ≤
      multiples 4 (P.sum Q) := by
  refine Submodule.map₂_le.2 ?_
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
  refine ⟨pairFields P Q u v, ?_⟩
  simp only [LinearMap.lsmul_apply, map_smul, LinearMap.smul_apply, smul_smul]
  norm_num

/-- **Twice the field is no sum of products of relations**: it is not a sum of products of even
combinations on the two balls. -/
theorem two_smul_notMem_products {P Q : Manifold (n + 1)} (hP : P.IsBall) (hQ : Q.IsBall) :
    (2 : ℤ) • Finsupp.single (theField (P.sum Q) le_rfl) 1 ∉
      ⨆ b, ⨆ b', Submodule.map₂ (pairFields P Q) (evenRelations.rel P hP b)
        (evenRelations.rel Q hQ b') := by
  intro h
  obtain ⟨y, hy⟩ := (iSup₂_le fun b b' => products_le hP hQ b b') h
  have h2 := DFunLike.congr_fun hy (theField (P.sum Q) le_rfl)
  simp only [LinearMap.lsmul_apply, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul] at h2
  omega

/-- **Over the integers the two ways of labelling innermost blobs differ**: twice the field on the
disjoint union of two balls labels the two balls, and is no sum of products of relations. -/
theorem not_gluedBlobLabels_le_products {P Q : Manifold (n + 1)} (hP : P.IsBall) (hQ : Q.IsBall)
    (c : (pointFields n).Field (P.sum Q).boundary) :
    ¬ evenRelations.gluedBlobLabels (P.sum Q) c ![firstBlob P Q, secondBlob P Q] ≤
      ⨆ b, ⨆ b', Submodule.map₂ (pairFields P Q) (evenRelations.rel P hP b)
        (evenRelations.rel Q hQ b') :=
  fun h => two_smul_notMem_products hP hQ
    (h (mem_gluedBlobLabels hP hQ c (smul_mem_multiples 2 _)))

end ComplementaryLemmas.EvenRelations

end

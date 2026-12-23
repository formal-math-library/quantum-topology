import Canon.Lemmas.Algebra.Homology.SemifreeResolution

/-!
# Semilinear functoriality of the semifree resolution

A map of complexes over a map of rings `φ : R →+* R'`, given by semilinear maps commuting with the
differentials, induces such a map of semifree resolutions: a generator, which is a pair of a
cycle of an earlier stage and an element, goes to the pair of the images. This is strictly
functorial and commutes with the augmentations.

## Main results

* `CochainComplex.SemifreeResolution.map`: the induced map;
* `map_id`, `map_comp`, `fTot_map`, `dTot_map`: its properties.
-/

universe u

open CategoryTheory

namespace CochainComplex.SemifreeResolution

variable {R R' R'' : Type u} [Ring R] [Ring R'] [Ring R'']

/-- A map of free modules over a map of rings, given on the bases. -/
noncomputable def freeMap {α β : Type*} (φ : R →+* R') (g : α → β) : (α →₀ R) →+ (β →₀ R') :=
  (Finsupp.mapDomain.addMonoidHom g).comp (Finsupp.mapRange.addMonoidHom φ.toAddMonoidHom)

@[simp]
lemma freeMap_single {α β : Type*} (φ : R →+* R') (g : α → β) (a : α) (r : R) :
    freeMap φ g (Finsupp.single a r) = Finsupp.single (g a) (φ r) := by
  simp [freeMap]

lemma freeMap_smul {α β : Type*} (φ : R →+* R') (g : α → β) (r : R) (x : α →₀ R) :
    freeMap φ g (r • x) = φ r • freeMap φ g x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single a s => simp [Finsupp.smul_single]

/-- A map of free modules followed by a map of bases. -/
lemma freeMap_comp_mapDomain {α β γ δ : Type*} (φ : R →+* R') (g : α → β) (g' : γ → δ)
    (i : α → γ) (i' : β → δ) (h : ∀ a, g' (i a) = i' (g a)) (x : α →₀ R) :
    freeMap φ g' (Finsupp.mapDomain i x) = Finsupp.mapDomain i' (freeMap φ g x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [Finsupp.mapDomain_add, hx, hy]
  | single a r => simp [Finsupp.mapDomain_single, h]

lemma freeMap_id {α : Type*} {g : α → α} (h : ∀ a, g a = a) (x : α →₀ R) :
    freeMap (RingHom.id R) g x = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single a r => simp [h]

lemma freeMap_freeMap {α β γ : Type*} (φ : R →+* R') (ψ : R' →+* R'') (g : α → β) (g' : β → γ)
    (g'' : α → γ) (h : ∀ a, g' (g a) = g'' a) (x : α →₀ R) :
    freeMap ψ g' (freeMap φ g x) = freeMap (ψ.comp φ) g'' x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single a r => simp [h]

variable {L : CochainComplex (ModuleCat.{u} R) ℤ} {L' : CochainComplex (ModuleCat.{u} R') ℤ}
  {L'' : CochainComplex (ModuleCat.{u} R'') ℤ} (φ : R →+* R')
  (f : ∀ n, L.X n →ₛₗ[φ] L'.X n)

/-- The maps of generators of a stage, compatible with the differential and the augmentation. -/
structure StageMap (k : ℕ) where
  /-- The maps of generators. -/
  g : ∀ n, (stage L k).G n → (stage L' k).G n
  d_comm : ∀ n z, (stage L' k).d n (freeMap φ (g n) z) =
    freeMap φ (g (n + 1)) ((stage L k).d n z)
  f_comm : ∀ n z, (stage L' k).f n (freeMap φ (g n) z) = f n ((stage L k).f n z)

variable {φ f}

/-- The map on the generators added to a stage. -/
noncomputable def StageMap.mapNew {k : ℕ} (S : StageMap (L := L) (L' := L') φ f k)
    (hf : ∀ n x, f (n + 1) (L.d n (n + 1) x) = L'.d n (n + 1) (f n x)) (n : ℤ)
    (p : (stage L k).New n) : (stage L' k).New n :=
  ⟨(freeMap φ (S.g (n + 1)) p.1.1, f n p.1.2), by rw [S.d_comm, p.2.1, map_zero],
    by rw [S.f_comm, p.2.2, hf]⟩

/-- The maps of generators of the following stage. -/
noncomputable def StageMap.nextG {k : ℕ} (S : StageMap (L := L) (L' := L') φ f k)
    (hf : ∀ n x, f (n + 1) (L.d n (n + 1) x) = L'.d n (n + 1) (f n x)) (n : ℤ) :
    (stage L (k + 1)).G n → (stage L' (k + 1)).G n :=
  Sum.map (S.g n) (S.mapNew hf n)

@[simp]
lemma StageMap.nextG_inlGen {k : ℕ} (S : StageMap (L := L) (L' := L') φ f k)
    (hf : ∀ n x, f (n + 1) (L.d n (n + 1) x) = L'.d n (n + 1) (f n x)) (n : ℤ)
    (s : (stage L k).G n) : S.nextG hf n (inlGen L k s) = inlGen L' k (S.g n s) := rfl

@[simp]
lemma StageMap.nextG_inrGen {k : ℕ} (S : StageMap (L := L) (L' := L') φ f k)
    (hf : ∀ n x, f (n + 1) (L.d n (n + 1) x) = L'.d n (n + 1) (f n x)) (n : ℤ)
    (p : (stage L k).New n) : S.nextG hf n (inrGen L k p) = inrGen L' k (S.mapNew hf n p) := rfl

/-- The following stage, compatibly with the differential and the augmentation. -/
noncomputable def StageMap.next {k : ℕ} (S : StageMap (L := L) (L' := L') φ f k)
    (hf : ∀ n x, f (n + 1) (L.d n (n + 1) x) = L'.d n (n + 1) (f n x)) :
    StageMap (L := L) (L' := L') φ f (k + 1) where
  g := S.nextG hf
  d_comm n z := by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single t r =>
      rw [freeMap_single]
      rcases eq_inlGen_or_inrGen L t with ⟨s, rfl⟩ | ⟨p, rfl⟩
      · rw [nextG_inlGen, stage_d_inlGen, stage_d_inlGen, freeMap_smul,
          freeMap_comp_mapDomain φ (S.g (n + 1)) (S.nextG hf (n + 1))
            (inlGen L k) (inlGen L' k) (S.nextG_inlGen hf _), ← S.d_comm, freeMap_single, map_one]
      · rw [nextG_inrGen, stage_d_inrGen, stage_d_inrGen, freeMap_smul,
          freeMap_comp_mapDomain φ (S.g (n + 1)) (S.nextG hf (n + 1))
            (inlGen L k) (inlGen L' k) (S.nextG_inlGen hf _)]
        rfl
  f_comm n z := by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single t r =>
      rw [freeMap_single]
      rcases eq_inlGen_or_inrGen L t with ⟨s, rfl⟩ | ⟨p, rfl⟩
      · rw [nextG_inlGen, stage_f_inlGen, stage_f_inlGen, LinearMap.map_smulₛₗ, ← S.f_comm,
          freeMap_single, map_one]
      · rw [nextG_inrGen, stage_f_inrGen, stage_f_inrGen, LinearMap.map_smulₛₗ]
        rfl

variable (φ f) (hf : ∀ n x, f (n + 1) (L.d n (n + 1) x) = L'.d n (n + 1) (f n x))

/-- The maps of generators of all stages. -/
noncomputable def stageMap : ∀ k, StageMap (L := L) (L' := L') φ f k
  | 0 => ⟨fun _ ↦ id, fun _ z ↦ by simp [show z = 0 from Finsupp.ext fun s ↦ PEmpty.elim s],
      fun _ z ↦ by simp [show z = 0 from Finsupp.ext fun s ↦ PEmpty.elim s]⟩
  | k + 1 => (stageMap k).next hf

/-- The map of generators of the resolutions. -/
noncomputable def genMap (n : ℤ) (g : Gen L n) : Gen L' n :=
  ⟨g.1, (stageMap φ f hf g.1).mapNew hf n g.2⟩

/-- The map of resolutions induced by a semilinear map of complexes. -/
noncomputable def map (n : ℤ) : (Gen L n →₀ R) →ₛₗ[φ] Gen L' n →₀ R' where
  toFun := freeMap φ (genMap φ f hf n)
  map_add' := map_add _
  map_smul' := freeMap_smul φ _

lemma map_single (n : ℤ) (g : Gen L n) (r : R) :
    map φ f hf n (Finsupp.single g r) = Finsupp.single (genMap φ f hf n g) (φ r) :=
  freeMap_single _ _ _ _

lemma incl_stageMap : ∀ (k : ℕ) (n : ℤ) (s : (stage L k).G n),
    incl L' k n ((stageMap φ f hf k).g n s) = genMap φ f hf n (incl L k n s)
  | 0, _, s => PEmpty.elim s
  | k + 1, n, Sum.inl s => incl_stageMap k n s
  | _ + 1, _, Sum.inr _ => rfl

/-- The induced map commutes with the differentials. -/
theorem dTot_map (n : ℤ) (x : Gen L n →₀ R) :
    dTot L' n (map φ f hf n x) = map φ f hf (n + 1) (dTot L n x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single g r =>
    rw [map_single, dTot, Finsupp.linearCombination_single, dTot,
      Finsupp.linearCombination_single, LinearMap.map_smulₛₗ]
    exact congrArg (φ r • ·) (freeMap_comp_mapDomain φ ((stageMap φ f hf g.1).g (n + 1))
      (genMap φ f hf (n + 1)) (incl L g.1 (n + 1)) (incl L' g.1 (n + 1))
      (fun s ↦ (incl_stageMap φ f hf _ _ s).symm) g.2.1.1).symm

/-- The induced map commutes with the augmentations. -/
theorem fTot_map (n : ℤ) (x : Gen L n →₀ R) :
    fTot L' n (map φ f hf n x) = f n (fTot L n x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single g r =>
    rw [map_single, fTot, Finsupp.linearCombination_single, fTot,
      Finsupp.linearCombination_single, LinearMap.map_smulₛₗ]
    rfl

lemma stageMap_id (f : ∀ n, L.X n →ₛₗ[RingHom.id R] L.X n)
    (hf : ∀ n x, f (n + 1) (L.d n (n + 1) x) = L.d n (n + 1) (f n x))
    (h : ∀ n x, f n x = x) :
    ∀ (k : ℕ) (n : ℤ) (s : (stage L k).G n), (stageMap (RingHom.id R) f hf k).g n s = s
  | 0, _, _ => rfl
  | k + 1, n, Sum.inl s => congrArg Sum.inl (stageMap_id f hf h k n s)
  | k + 1, n, Sum.inr _ =>
    congrArg Sum.inr (Subtype.ext (Prod.ext (freeMap_id (stageMap_id f hf h k (n + 1)) _) (h n _)))

/-- The identity induces the identity. -/
theorem map_id (f : ∀ n, L.X n →ₛₗ[RingHom.id R] L.X n)
    (hf : ∀ n x, f (n + 1) (L.d n (n + 1) x) = L.d n (n + 1) (f n x))
    (h : ∀ n x, f n x = x) (n : ℤ) (x : Gen L n →₀ R) :
    map (RingHom.id R) f hf n x = x :=
  freeMap_id (g := genMap (RingHom.id R) f hf n) (fun g ↦ Sigma.ext rfl (heq_of_eq (Subtype.ext
    (Prod.ext (freeMap_id (stageMap_id f hf h g.1 (n + 1)) _) (h n _))))) x

variable (ψ : R' →+* R'') (g : ∀ n, L'.X n →ₛₗ[ψ] L''.X n)
  (hg : ∀ n x, g (n + 1) (L'.d n (n + 1) x) = L''.d n (n + 1) (g n x))
  (e : ∀ n, L.X n →ₛₗ[ψ.comp φ] L''.X n)
  (he : ∀ n x, e (n + 1) (L.d n (n + 1) x) = L''.d n (n + 1) (e n x))
  (h : ∀ n x, g n (f n x) = e n x)

include h in
lemma stageMap_comp : ∀ (k : ℕ) (n : ℤ) (s : (stage L k).G n),
    (stageMap ψ g hg k).g n ((stageMap φ f hf k).g n s) = (stageMap (ψ.comp φ) e he k).g n s
  | 0, _, _ => rfl
  | k + 1, n, Sum.inl s => congrArg Sum.inl (stageMap_comp k n s)
  | k + 1, n, Sum.inr _ => congrArg Sum.inr (Subtype.ext (Prod.ext
      (freeMap_freeMap φ ψ _ _ _ (stageMap_comp k (n + 1)) _) (h n _)))

include h in
/-- The induced maps compose. -/
theorem map_comp (n : ℤ) (x : Gen L n →₀ R) :
    map ψ g hg n (map φ f hf n x) = map (ψ.comp φ) e he n x :=
  freeMap_freeMap φ ψ (genMap φ f hf n) (genMap ψ g hg n) (genMap (ψ.comp φ) e he n)
    (fun a ↦ Sigma.ext rfl (heq_of_eq (Subtype.ext (Prod.ext
      (freeMap_freeMap φ ψ _ _ _ (stageMap_comp φ f hf ψ g hg e he h a.1 (n + 1)) _) (h n _)))))
    x

end CochainComplex.SemifreeResolution

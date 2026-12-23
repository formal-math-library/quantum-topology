import Canon.FoamCategories.Webster.Proofs.RedOrder.Coefficients

/-!
# The relations at the last strand modulo dots

Reducing the coefficients modulo the dots of colours that occur once keeps the relations at the
last strand independent: they still have a cokernel of finite dimension.

## Main definitions

* `FloerLinks.Webster.RedOrder.reduceCoeffs`: coefficients modulo the dots.
* `FloerLinks.Webster.RedOrder.modRelationMap`: the relations on them.

## Main statements

* `FloerLinks.Webster.RedOrder.modRelationMap_eq_zero`: the relations are independent.
* `FloerLinks.Webster.RedOrder.finrank_map_reduceCoeffs_step`: the recursion in the degree.
-/

noncomputable section

namespace FloerLinks.Webster.RedOrder

universe u v

open Canon Canon.Stendhal
open Canon.StendhalAlgebra (e x tau)
open Canon.TensorProductAlgebra (ofStendhal corner degreePiece)
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

/-- The dimension of a subspace is that of its image and of its part in the kernel. -/
theorem finrank_map_add_finrank_inf_ker {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (X : Submodule k V) [FiniteDimensional k X] (f : V →ₗ[k] W) :
    Module.finrank k (X.map f) + Module.finrank k (X ⊓ LinearMap.ker f : Submodule k V) =
      Module.finrank k X := by
  rw [← (f.domRestrict X).finrank_range_add_finrank_ker, LinearMap.range_domRestrict]
  congr 1
  have : LinearMap.ker (f.domRestrict X) = (X ⊓ LinearMap.ker f).comap X.subtype := by
    ext v
    simp [LinearMap.mem_ker]
  rw [this]
  exact (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq.symm

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k] {P : KLRParameters D k}
  {m L : ℕ} {lam : Fin m → I → ℕ} {Λ : Fin L → I → ℕ} {ν N : I →₀ ℕ}
  {π : Placement lam Λ ν N} {p : Option I} (h : AddsLastStrand π p) (S : Set I) (z : Triple N L)

variable (P) in
/-- Coefficients modulo the dots of colours in `S`. -/
def reduceCoeffs : (ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν)) →ₗ[k]
    ℕ →₀ (h.lengths z → ModDots P lam ν S) :=
  Finsupp.mapRange.linearMap ((dotSpace P lam ν S).mkQ.compLeft _)

/-- Its entries. -/
@[simp] theorem reduceCoeffs_apply (G : ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν))
    (c : ℕ) (d : h.lengths z) :
    reduceCoeffs P h S z G c d = (dotSpace P lam ν S).mkQ (G c d) := by
  simp [reduceCoeffs]

/-- Coefficients vanish modulo the dots when their entries lie in the space of the dots. -/
theorem reduceCoeffs_eq_zero_iff (G : ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν)) :
    reduceCoeffs P h S z G = 0 ↔ ∀ c d, G c d ∈ dotSpace P lam ν S := by
  simp only [Finsupp.ext_iff, funext_iff, reduceCoeffs_apply, Finsupp.zero_apply, Pi.zero_apply,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

/-- Reduction commutes with the shift. -/
theorem reduceCoeffs_mapDomain (G : ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν)) :
    reduceCoeffs P h S z (G.mapDomain Nat.succ) =
      (reduceCoeffs P h S z G).mapDomain Nat.succ :=
  (Finsupp.mapDomain_mapRange _ _ _ (map_zero _) (map_add _)).symm

/-- Reduction commutes with the iterated shift. -/
theorem reduceCoeffs_iterate (G : ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν)) :
    ∀ c, reduceCoeffs P h S z ((Finsupp.mapDomain Nat.succ)^[c] G) =
      (Finsupp.mapDomain Nat.succ)^[c] (reduceCoeffs P h S z G)
  | 0 => rfl
  | c + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', reduceCoeffs_mapDomain,
      reduceCoeffs_iterate G c]

/-- Reduction is surjective. -/
theorem reduceCoeffs_surjective : Function.Surjective (reduceCoeffs P h S z) :=
  Finsupp.mapRange_surjective _ (map_zero _) fun v => by
    choose r hr using fun d => Submodule.mkQ_surjective (dotSpace P lam ν S) (v d)
    exact ⟨r, funext hr⟩

variable (P) in
/-- Multiples of fixed coefficients by the quotient by the dots. -/
def modScaleBy (G : ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν)) :
    ModDots P lam ν S →ₗ[k] ℕ →₀ (h.lengths z → ModDots P lam ν S) :=
  (dotSpace P lam ν S).liftQ ((reduceCoeffs P h S z).comp (h.scaleBy P z G)) fun b hb => by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, reduceCoeffs_eq_zero_iff]
    intro c d
    simpa [AddsLastStrand.scaleBy, AddsLastStrand.scale] using mul_mem_dotSpace hb (G c d)

/-- Its value on a class. -/
theorem modScaleBy_mkQ (G : ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν))
    (b : TensorProductAlgebra P lam ν) :
    modScaleBy P h S z G ((dotSpace P lam ν S).mkQ b) =
      reduceCoeffs P h S z (h.scale P z b G) := rfl

variable (P) in
/-- The relations on coefficients modulo the dots. -/
def modRelationMap : (ℕ →₀ (h.lengths z → ModDots P lam ν S)) →ₗ[k]
    ℕ →₀ (h.lengths z → ModDots P lam ν S) :=
  Finsupp.lsum k fun c => ∑ d : h.lengths z,
    ((Finsupp.lmapDomain (h.lengths z → ModDots P lam ν S) k Nat.succ) ^ c).comp
      ((modScaleBy P h S z (h.coord P z (h.relation P z d))).comp (LinearMap.proj d))

/-- Its value on one power of the dot. -/
theorem modRelationMap_single (c : ℕ) (v : h.lengths z → ModDots P lam ν S) :
    modRelationMap P h S z (Finsupp.single c v) = ∑ d : h.lengths z,
      (Finsupp.mapDomain Nat.succ)^[c]
        (modScaleBy P h S z (h.coord P z (h.relation P z d)) (v d)) := by
  rw [modRelationMap, Finsupp.lsum_single, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [LinearMap.comp_apply, Module.End.pow_apply]
  rfl

/-- The relations commute with reduction. -/
theorem modRelationMap_reduceCoeffs
    (G : ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν)) :
    modRelationMap P h S z (reduceCoeffs P h S z G) =
      reduceCoeffs P h S z (h.relationMap P z G) := by
  induction G using Finsupp.induction_linear with
  | zero => simp
  | add G H hG hH => simp only [map_add, hG, hH]
  | single c v =>
    rw [h.relationMap_single, map_sum,
      show reduceCoeffs P h S z (Finsupp.single c v) =
        Finsupp.single c fun d => (dotSpace P lam ν S).mkQ (v d) by
      rw [reduceCoeffs, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]; rfl,
      modRelationMap_single]
    exact Finset.sum_congr rfl fun d _ => by rw [modScaleBy_mkQ, reduceCoeffs_iterate]

variable (P) in
/-- Restriction of coefficients modulo the dots to the strands left over. -/
def modRestrict : (ℕ →₀ (h.lengths z → ModDots P lam ν S)) →ₗ[k]
    ℕ →₀ (h.lengths z → ModDots P lam ν S) :=
  Finsupp.mapRange.linearMap (LinearMap.pi fun d =>
    ((dotSpace P lam ν S).mapQ (dotSpace P lam ν S)
      (LinearMap.mulRight k (TensorProductAlgebra.e P lam (h.inner z d)))
      fun _ hy => mul_mem_dotSpace hy _).comp (LinearMap.proj d))

/-- Restriction commutes with reduction. -/
theorem modRestrict_reduceCoeffs (G : ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν)) :
    modRestrict P h S z (reduceCoeffs P h S z G) = reduceCoeffs P h S z (h.restrict P z G) :=
  Finsupp.ext fun c => funext fun d => by
    simp [modRestrict, AddsLastStrand.restrict]
    rfl

variable {S z}

/-- The relations modulo the dots are independent. -/
theorem modRelationMap_eq_zero (hp : p ≠ none)
    {F : ℕ →₀ (h.lengths z → ModDots P lam ν S)} (hF : modRestrict P h S z F = F)
    (h0 : modRelationMap P h S z F = 0) : F = 0 := by
  let Φ := h.relationMap P z + (LinearMap.id - h.restrict P z)
  let Φ' := modRelationMap P h S z + (LinearMap.id - modRestrict P h S z)
  have hΦq : ∀ G, Φ' (reduceCoeffs P h S z G) = reduceCoeffs P h S z (Φ G) := fun G => by
    simp only [Φ, Φ', LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply, map_add,
      map_sub, modRelationMap_reduceCoeffs, modRestrict_reduceCoeffs]
  have hle : LinearMap.ker ((h.evalT P z).comp (h.restrict P z)) ≤ LinearMap.range Φ := by
    intro G hG
    have h1 := (h.evalT_eq_zero_iff (h.restrict_mem G) fun h' => absurd h' hp).1 hG
    rw [h.relations_eq_range hp] at h1
    obtain ⟨H, hH⟩ := h1
    refine ⟨h.restrict P z H + (G - h.restrict P z G), ?_⟩
    simp only [Φ, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply, map_add, map_sub,
      h.relationMap_restrict, hH, h.restrict_eq_self (h.restrict_mem G),
      h.restrict_eq_self (h.restrict_mem H)]
    abel
  have hinj : Function.Injective Φ' := by
    refine injective_of_commute_shift Φ' (fun F => ?_) ?_
    · obtain ⟨G, rfl⟩ := reduceCoeffs_surjective h S z F
      rw [← reduceCoeffs_mapDomain, hΦq, hΦq, ← reduceCoeffs_mapDomain]
      congr 1
      simp only [Φ, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
        h.relationMap_shift, h.restrict_shift]
      rw [show Finsupp.mapDomain Nat.succ (h.relationMap P z G + (G - h.restrict P z G)) =
        Finsupp.lmapDomain _ k Nat.succ (h.relationMap P z G + (G - h.restrict P z G)) from rfl,
        map_add, map_sub]
      rfl
    · have hfin : FiniteDimensional k ((ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν)) ⧸
          LinearMap.range Φ) := by
        have : FiniteDimensional k ((ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν)) ⧸
            LinearMap.ker ((h.evalT P z).comp (h.restrict P z))) :=
          LinearEquiv.finiteDimensional
            ((h.evalT P z).comp (h.restrict P z)).quotKerEquivRange.symm
        exact Module.Finite.of_surjective (Submodule.factor hle) (Submodule.factor_surjective hle)
      refine Module.Finite.of_surjective
        ((LinearMap.range Φ).mapQ (LinearMap.range Φ') (reduceCoeffs P h S z) ?_) ?_
      · rintro _ ⟨G, rfl⟩
        exact ⟨reduceCoeffs P h S z G, hΦq G⟩
      · intro y
        obtain ⟨F, rfl⟩ := Submodule.mkQ_surjective _ y
        obtain ⟨G, rfl⟩ := reduceCoeffs_surjective h S z F
        exact ⟨Submodule.Quotient.mk G, rfl⟩
  refine hinj ?_
  simp [Φ', h0, hF]

variable (g : h.Degrees P z) (r : h.lengths z → ℤ) (w : Triple ν m)

/-- Homogeneous coefficients modulo the dots are their constant terms and a shift. -/
theorem finrank_map_reduceCoeffs_step (hp : p ≠ none) (hdot : p ≠ none → 0 < g.dot) (δ : ℤ) :
    Module.finrank k ((h.gradedCoeffs g r w δ).map (reduceCoeffs P h S z)) =
      Module.finrank k ((h.gradedCoeffs g r w (δ - g.dot)).map (reduceCoeffs P h S z)) +
        ∑ d : h.lengths z, Module.finrank k (modCorner P lam S w (h.inner z d) (δ - r d)) := by
  set q := reduceCoeffs P h S z
  have hG : ∀ F ∈ (h.gradedCoeffs g r w δ).map q,
      Finsupp.comapDomain Nat.succ F Nat.succ_injective.injOn ∈
        (h.gradedCoeffs g r w (δ - g.dot)).map q ∧
      ∀ d, F 0 d ∈ modCorner P lam S w (h.inner z d) (δ - r d) := by
    rintro _ ⟨G, hG, rfl⟩
    refine ⟨⟨_, (h.gradedCoeffsEquiv g r w hp δ ⟨G, hG⟩).1.2, ?_⟩,
      fun d => ⟨_, ((h.gradedCoeffsEquiv g r w hp δ ⟨G, hG⟩).2 d).2, ?_⟩⟩
    · exact Finsupp.ext fun c => funext fun d => by
        simp [q, AddsLastStrand.gradedCoeffsEquiv, Finsupp.comapDomain_apply]
    · simp [q, AddsLastStrand.gradedCoeffsEquiv]
  let f : (h.gradedCoeffs g r w δ).map q →ₗ[k]
      ((h.gradedCoeffs g r w (δ - g.dot)).map q) ×
        ((d : h.lengths z) → modCorner P lam S w (h.inner z d) (δ - r d)) :=
    { toFun := fun F => (⟨_, (hG F.1 F.2).1⟩, fun d => ⟨_, (hG F.1 F.2).2 d⟩)
      map_add' := fun F F' => Prod.ext (Subtype.ext <| Finsupp.ext fun _ => rfl) rfl
      map_smul' := fun a F => Prod.ext (Subtype.ext <| Finsupp.ext fun _ => rfl) rfl }
  have hf : Function.Bijective f := by
    refine ⟨fun F F' e => Subtype.ext (Finsupp.ext fun c => ?_), fun ⟨⟨_, G, hG', rfl⟩, v⟩ => ?_⟩
    · rcases c with _ | c
      · exact funext fun d => congrArg (fun y => (y.2 d).1) e
      · have := congrArg (fun y => y.1.1 c) e
        simpa [f, Finsupp.comapDomain_apply] using this
    · choose a ha hav using fun d => (v d).2
      let G₀ := (h.gradedCoeffsEquiv g r w hp δ).symm (⟨G, hG'⟩, fun d => ⟨a d, ha d⟩)
      refine ⟨⟨q G₀.1, G₀.1, G₀.2, rfl⟩, Prod.ext (Subtype.ext ?_) (funext fun d => Subtype.ext ?_)⟩
      · exact Finsupp.ext fun c => funext fun d => by
          simp [f, q, G₀, AddsLastStrand.gradedCoeffsEquiv, Finsupp.comapDomain_apply,
            Finsupp.mapDomain_apply Nat.succ_injective]
      · simpa [f, q, G₀, AddsLastStrand.gradedCoeffsEquiv, Finsupp.mapDomain_of_notMem_range]
          using hav d
  have := h.finiteDimensional_gradedCoeffs g r w hdot (δ - g.dot)
  have : FiniteDimensional k ((h.gradedCoeffs g r w (δ - g.dot)).map q) :=
    Module.Finite.map _ _
  have : Module.Free k ((h.gradedCoeffs g r w (δ - g.dot)).map q) :=
    @Module.Free.of_divisionRing k ((h.gradedCoeffs g r w (δ - g.dot)).map q) _
      (Submodule.addCommGroup _) (Submodule.module _)
  rw [(LinearEquiv.ofBijective f hf).finrank_eq, Module.finrank_prod, Module.finrank_pi_fintype]

end FloerLinks.Webster.RedOrder

end

/-
The total complex of the resolutions of the singular cochains of the open parts.
-/
import Canon.Lemmas.ComparisonTheorems.DeligneWeights.LowDegrees
import Canon.Lemmas.ComparisonTheorems.DeligneWeights.OpenPart
import Canon.Lemmas.ComparisonTheorems.DeligneWeights.SingularBlocks

/-!
# The total complex of the resolutions of the singular cochains

The complex of the sections of the singular cochains of the open parts, and the total complex of the
resolutions of the constants, both map to the total complex of the resolutions of the singular
cochains.  These maps are quasi-isomorphisms, also for the canonical truncations to the degrees
`≤ m + p` on the level `p`.

## Main results

* `FurtherNotions.CompactifiedHypercovering.isQuasiIsoOn_toSingular`
* `FurtherNotions.CompactifiedHypercovering.isQuasiIsoOn_toSingular_truncation`
* `FurtherNotions.CompactifiedHypercovering.isQuasiIsoOn_constantSections`
-/

open AlgebraicTopology CategoryTheory Opposite FurtherNotions FurtherNotions.Godement
  FurtherNotions.WeightFiltration TopCat TopologicalSpace ComparisonTheorems.DeligneWeights

set_option backward.isDefEq.respectTransparency false

noncomputable section

attribute [local instance] Module.Grassmannian.classicalTopology

namespace FurtherNotions.CompactifiedHypercovering

variable {M : Type} [TopologicalSpace M] {X : ComplexVariety M} {r : ℕ}
  (H : CompactifiedHypercovering X r)

/-! ### The complex of the pushed cochains -/

/-- The coboundary of the pushed cochains has square zero. -/
theorem pushedDifferential_comp (p : Fin (r + 1)) (b : ℕ) :
    H.pushedDifferential p b ≫ H.pushedDifferential p (b + 1) = 0 :=
  ((Presheaf.pushforward _ (H.inclusion p)).map_comp _ _).symm.trans
    ((congrArg (Presheaf.pushforward _ (H.inclusion p)).map (cochainD_comp _ b)).trans
      ((Presheaf.pushforward _ (H.inclusion p)).map_zero _ _))

/-- The faces commute with the coboundary of the pushed cochains. -/
theorem pushedFace_differential (p : ℕ) (hp : p + 1 < r + 1) (j : Fin (p + 2)) (b : ℕ) :
    H.pushedFace p hp j b ≫ (Presheaf.pushforward _ (H.levelFace p hp j)).map
        (H.pushedDifferential ⟨p + 1, hp⟩ b) =
      H.pushedDifferential ⟨p, Nat.lt_of_succ_lt hp⟩ b ≫ H.pushedFace p hp j (b + 1) := by
  let f := TopCat.ofHom (H.openPartFace p hp j)
  have h : onOpensMap (singularCochains b) f ≫ (Presheaf.pushforward _ f).map (cochainD _ b) =
      cochainD _ b ≫ onOpensMap (singularCochains (b + 1)) f := by
    ext V : 2
    exact congrArg ModuleCat.Hom.hom ((singularDifferential b).naturality _)
  exact ((Presheaf.pushforward _ (H.inclusion _)).map_comp _ _).symm.trans
    ((congrArg (Presheaf.pushforward _ (H.inclusion _)).map h).trans
      ((Presheaf.pushforward _ (H.inclusion _)).map_comp _ _))

/-- The coboundary of the total complex of the pushed cochains has square zero. -/
theorem pushedCoboundary_pushedCoboundary (x : Sections H.pushedCochains) :
    H.pushedCoboundary (H.pushedCoboundary x) = 0 :=
  totalCoboundary_totalCoboundary x H.pushedDifferential_comp H.pushedFace_differential
    (levelCoboundary_levelCoboundary x
      (fun g hg b => (Presheaf.pushforward _ (H.inclusion _)).map
        (onOpensMap (singularCochains b) (H.openMap g hg)))
      fun g hg g' hg' b => ((Presheaf.pushforward _ (H.inclusion _)).map_comp _ _).symm.trans
        (congrArg (Presheaf.pushforward _ (H.inclusion _)).map
          (onOpensMap_comp (singularCochains b) (H.openMap g' hg') (H.openMap g hg))))

/-! ### The parts of the complexes -/

/-- The coboundary of the next term of the canonical resolutions depends on the terms before. -/
theorem outerCoboundary_eq_zero_of_lt {G : ∀ p, ℕ → Coefficients (H.level p)} {v : Sections G}
    {p : Fin (r + 1)} {a b : ℕ} (h : ∀ a' < a, v p a' b = 0) : outerCoboundary v p a b = 0 := by
  rcases a with _ | a
  · rfl
  · exact (congrArg (((differential (a + 1)).app (G p b)).app (op ⊤)).hom
      (h a a.lt_succ_self)).trans (map_zero _)

/-- A section of a total complex by its parts. -/
def sectionsEquiv (G : ∀ p, ℕ → Coefficients (H.level p)) : Sections G ≃ₗ[ℚ]
    ∀ i : Fin (r + 1) × ℕ, ∀ b, ((power (i.2 + 1)).obj (G i.1 b)).obj (op ⊤) where
  toFun x i := x i.1 i.2
  invFun y p a := y (p, a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- An element of the total complex of the singular cochains by its parts. -/
def singularEquiv : H.SingularSections ≃ₗ[ℚ] ∀ i : Fin (r + 1) × ℕ, H.Block i.1 i.2 where
  toFun y i q b := y q i.1 i.2 b
  invFun z q p a b := z (p, a) q b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The part of the coboundary of an element depends on this part and on the earlier ones. -/
theorem singularEquiv_singularSectionsCoboundary (y : H.SingularSections) (i : Fin (r + 1) × ℕ)
    (h : ∀ j < i, H.singularEquiv y j = 0) :
    H.singularEquiv (H.singularSectionsCoboundary y) i =
      H.blockD i.1 i.2 (H.singularEquiv y i) := by
  obtain ⟨p, a⟩ := i
  funext q b
  refine (H.singularSectionsCoboundary_apply y q p a b).trans ?_
  rw [outerCoboundary_eq_zero_of_lt H fun a' ha => ?_, levelCoboundary_eq_zero fun p' hp e => ?_]
  · simp only [smul_zero, add_zero]
    rfl
  · exact congrFun₂ (h (⟨p', Nat.lt_of_succ_lt hp⟩, a) (Prod.mk_lt_mk_iff_left.2 (by
      rw [e]
      exact Nat.lt_succ_self p'))) q b
  · exact congrFun₂ (h (p, a') (Prod.mk_lt_mk_iff_right.2 ha)) q b

/-- The elements without parts in the degrees above `m + p`. -/
def singularLow (m : ℤ) : Submodule ℚ H.SingularSections where
  carrier := {y | ∀ (q : ℕ) (p : Fin (r + 1)) (a b : ℕ), m + (p : ℕ) < q + b → y q p a b = 0}
  zero_mem' _ _ _ _ _ := rfl
  add_mem' hx hy q p a b h :=
    (congrArg₂ (· + ·) (hx q p a b h) (hy q p a b h)).trans (add_zero _)
  smul_mem' c _ hx q p a b h := (congrArg (c • ·) (hx q p a b h)).trans (smul_zero c)

/-- The **truncation** of the total complex of the singular cochains to the degrees `≤ m + p`. -/
def singularTruncation (m : ℤ) : Submodule ℚ H.SingularSections :=
  H.singularLow m ⊓ (H.singularLow m).comap H.singularSectionsCoboundary

/-- The truncation is closed under the coboundary. -/
theorem singularSectionsCoboundary_mem {m : ℤ} {y : H.SingularSections}
    (hy : y ∈ H.singularTruncation m) : H.singularSectionsCoboundary y ∈ H.singularTruncation m :=
  ⟨hy.2, (congrArg (· ∈ H.singularLow m)
    (H.singularSectionsCoboundary_singularSectionsCoboundary y)).mpr (zero_mem _)⟩

/-- Above the degrees of the truncation the coboundary of an element is that of the single parts. -/
theorem singularSectionsCoboundary_eq_blockD {m : ℤ} {y : H.SingularSections}
    (hy : y ∈ H.singularLow m) {q : ℕ} {p : Fin (r + 1)} {a b : ℕ} (h : m + (p : ℕ) < q + b) :
    H.singularSectionsCoboundary y q p a b = H.blockD p a (H.singularEquiv y (p, a)) q b := by
  refine (H.singularSectionsCoboundary_apply y q p a b).trans ?_
  rw [outerCoboundary_eq_zero fun a' => hy q p a' b h,
    levelCoboundary_eq_zero fun p' hp e => hy q _ a b (by subst e; push_cast at h ⊢; omega)]
  simp only [smul_zero, add_zero]
  rfl

/-- The truncation is the product of the truncations of the parts. -/
theorem mem_singularTruncation_iff {m : ℤ} {y : H.SingularSections} :
    y ∈ H.singularTruncation m ↔ ∀ i : Fin (r + 1) × ℕ, H.singularEquiv y i ∈
      truncated (H.blockD i.1 i.2) (totalLow (cochainBicomplex (H.inclusion i.1) i.2))
        (m + (i.1 : ℕ)) := by
  constructor
  · rintro ⟨h, h'⟩ ⟨p, a⟩
    exact ⟨totalLow_eq_iff.2 fun q b hq => h q p a b hq, totalLow_eq_iff.2 fun q b hq =>
      (H.singularSectionsCoboundary_eq_blockD h hq).symm.trans (h' q p a b hq)⟩
  · intro h
    have h0 : y ∈ H.singularLow m := fun q p a b hq => totalLow_eq_iff.1 (h (p, a)).1 q b hq
    exact ⟨h0, fun q p a b hq => (H.singularSectionsCoboundary_eq_blockD h0 hq).trans
      (totalLow_eq_iff.1 (h (p, a)).2 q b hq)⟩

section

variable {H} {G : ∀ p, ℕ → Coefficients (H.level p)} (d : ∀ p b, G p b ⟶ G p (b + 1))

/-- The differential of the part of a total complex of sections that belongs to one level and to one
term of the canonical resolutions. -/
def partD (p : Fin (r + 1)) (a : ℕ) : (∀ b, ((power (a + 1)).obj (G p b)).obj (op ⊤)) →ₗ[ℚ]
    ∀ b, ((power (a + 1)).obj (G p b)).obj (op ⊤) :=
  sequenceD fun b => (((power (a + 1)).map (d p b)).app (op ⊤)).hom

variable {d}

/-- The truncation is the product of the truncations of the parts. -/
theorem mem_sectionTruncation_iff_truncated {m : ℤ} {x : Sections G} :
    x ∈ sectionTruncation d m ↔ ∀ i : Fin (r + 1) × ℕ, H.sectionsEquiv G x i ∈
      truncated (partD d i.1 i.2) sequenceLow (m + (i.1 : ℕ)) := by
  rw [mem_sectionTruncation_iff]
  constructor
  · rintro h ⟨p, a⟩
    refine ⟨sequenceLow_eq_iff.2 fun b hb => (h p a b).2 hb, sequenceLow_eq_iff.2 fun b hb => ?_⟩
    rcases b with _ | b
    · rfl
    · have hb' : m + (p : ℕ) ≤ b := by
        push_cast at hb
        omega
      rcases hb'.eq_or_lt with h' | h'
      · exact (h p a b).1 h'.symm
      · exact innerCoboundary_succ_eq_zero ((h p a b).2 h')
  · exact fun h p a b => ⟨fun hb => sequenceLow_eq_iff.1 (h (p, a)).2 (b + 1)
      (by push_cast; omega), sequenceLow_eq_iff.1 (h (p, a)).1 b⟩

/-- The part of the coboundary of a section depends on this part and on the earlier ones. -/
theorem sectionsEquiv_totalCoboundary {f : ∀ p hp j b, G ⟨p, Nat.lt_of_succ_lt hp⟩ b ⟶
      (Presheaf.pushforward _ (H.levelFace p hp j)).obj (G ⟨p + 1, hp⟩ b)} (x : Sections G)
    (i : Fin (r + 1) × ℕ) (h : ∀ j < i, H.sectionsEquiv G x j = 0) :
    H.sectionsEquiv G (totalCoboundary d f x) i = partD d i.1 i.2 (H.sectionsEquiv G x i) := by
  obtain ⟨p, a⟩ := i
  funext b
  refine (totalCoboundary_apply d f x p a b).trans ?_
  rw [outerCoboundary_eq_zero_of_lt H fun a' ha => ?_, levelCoboundary_eq_zero fun p' hp e => ?_]
  · simp only [smul_zero, add_zero]
    rcases b with _ | b <;> rfl
  · exact congrFun (h (⟨p', Nat.lt_of_succ_lt hp⟩, a) (Prod.mk_lt_mk_iff_left.2 (by
      rw [e]
      exact Nat.lt_succ_self p'))) b
  · exact congrFun (h (p, a') (Prod.mk_lt_mk_iff_right.2 ha)) b

end

variable {H} in
/-- The map to the resolutions respects the bound on the degrees. -/
theorem toSingular_mem {m : ℤ} {x : Sections H.pushedCochains}
    (hx : x ∈ sectionTruncation H.pushedDifferential m) : H.toSingular x ∈ H.singularLow m := by
  intro q p a b h
  rcases b with _ | b
  · refine (H.rowMap_zero p a (x p a) q).trans ?_
    rw [(mem_sectionTruncation_iff.1 hx p a q).2 (by simpa using h), map_zero]
  · exact H.rowMap_succ p a (x p a) q b

/-- On each part the map to the resolutions is a quasi-isomorphism. -/
theorem isQuasiIsoOn_rowMap (p : Fin (r + 1)) (a : ℕ) :
    IsQuasiIsoOn (k := ℚ) (H.rowD p a) (H.blockD p a) (H.rowMap p a) ⊤ ⊤ := by
  have := t2Space_openPart H p
  exact isQuasiIsoOn_cochains (j := H.inclusion p) (a := a) (paracompactSpace_openPart H p)

/-- The truncation of the pushed cochains is closed under the coboundary. -/
theorem pushedCoboundary_mem_sectionTruncation {m : ℤ} {x : Sections H.pushedCochains}
    (hx : x ∈ sectionTruncation H.pushedDifferential m) :
    H.pushedCoboundary x ∈ sectionTruncation H.pushedDifferential m :=
  totalCoboundary_mem_sectionTruncation H.pushedDifferential_comp H.pushedFace_differential hx

/-- The map to the complex of the resolutions respects the truncations. -/
theorem toSingular_mem_singularTruncation {m : ℤ} {x : Sections H.pushedCochains}
    (hx : x ∈ sectionTruncation H.pushedDifferential m) :
    H.toSingular x ∈ H.singularTruncation m :=
  ⟨toSingular_mem hx, (congrArg (· ∈ H.singularLow m) (H.toSingular_pushedCoboundary x)).mp
    (toSingular_mem (H.pushedCoboundary_mem_sectionTruncation hx))⟩

/-- **The resolutions of the singular cochains resolve the truncations.** -/
theorem isQuasiIsoOn_toSingular_truncation (m : ℤ) :
    IsQuasiIsoOn H.pushedCoboundary H.singularSectionsCoboundary H.toSingular
      (sectionTruncation H.pushedDifferential m) (H.singularTruncation m) :=
  isQuasiIsoOn_of_blocks (H.sectionsEquiv H.pushedCochains) H.singularEquiv
    (d := fun i => H.rowD i.1 i.2) (d' := fun i => H.blockD i.1 i.2)
    (g := fun i => H.rowMap i.1 i.2) (fun _ => mem_sectionTruncation_iff_truncated)
    (fun _ => H.mem_singularTruncation_iff) H.pushedCoboundary_pushedCoboundary
    H.singularSectionsCoboundary_singularSectionsCoboundary H.toSingular_pushedCoboundary
    sectionsEquiv_totalCoboundary H.singularEquiv_singularSectionsCoboundary (fun _ _ => rfl)
    (fun _ hx => H.pushedCoboundary_mem_sectionTruncation hx)
    (fun _ hy => H.singularSectionsCoboundary_mem hy)
    (fun _ hx => H.toSingular_mem_singularTruncation hx)
    fun i => isQuasiIsoOn_truncated_columns (H.isQuasiIsoOn_rowMap i.1 i.2) _

/-- **The resolutions of the singular cochains resolve the singular cochains.** -/
theorem isQuasiIsoOn_toSingular :
    IsQuasiIsoOn (k := ℚ) H.pushedCoboundary H.singularSectionsCoboundary H.toSingular ⊤ ⊤ :=
  isQuasiIsoOn_of_blocks (H.sectionsEquiv H.pushedCochains) H.singularEquiv
    (d := fun i => H.rowD i.1 i.2) (d' := fun i => H.blockD i.1 i.2)
    (g := fun i => H.rowMap i.1 i.2) (W := fun _ => ⊤) (W' := fun _ => ⊤) (fun _ => by simp)
    (fun _ => by simp) H.pushedCoboundary_pushedCoboundary
    H.singularSectionsCoboundary_singularSectionsCoboundary H.toSingular_pushedCoboundary
    sectionsEquiv_totalCoboundary H.singularEquiv_singularSectionsCoboundary (fun _ _ => rfl)
    (fun _ _ => Submodule.mem_top) (fun _ _ => Submodule.mem_top) (fun _ _ => Submodule.mem_top)
    fun i => H.isQuasiIsoOn_rowMap i.1 i.2

/-! ### The constants -/

/-- The constants as elements of the total complex of the singular cochains. -/
def constantSections : Sections (H.directImage rationals) →ₗ[ℚ] H.SingularSections :=
  LinearMap.single ℚ _ 0 ∘ₗ H.coefficientMap constants

/-- The map from the resolutions of the constants is a map of complexes. -/
theorem constantSections_coefficientCoboundary (v : Sections (H.directImage rationals)) :
    H.constantSections (H.coefficientCoboundary rationals v) =
      H.singularSectionsCoboundary (H.constantSections v) := by
  have h0 (w : Sections (H.directImage rationals)) :
      H.constantSections w 0 = H.coefficientMap constants w := rfl
  have h1 (w : Sections (H.directImage rationals)) (q : ℕ) : H.constantSections w (q + 1) = 0 := rfl
  have h (y : H.SingularSections) (q : ℕ) : H.singularSectionsCoboundary y (q + 1) =
      H.coefficientMap (singularDifferential q) (y q) +
        (-1 : ℚ) ^ (q + 1) • H.coefficientCoboundary _ (y (q + 1)) := rfl
  funext q
  rcases q with _ | _ | q
  · exact coefficientMap_coefficientCoboundary H constants v
  · rw [h, h0, h1, h1, coefficientMap_coefficientMap, constants_comp, coefficientMap_zero, map_zero,
      smul_zero, add_zero]
  · rw [h, h1, h1, h1, map_zero, map_zero, smul_zero, add_zero]

/-- The part of this map. -/
def columnMap (p : Fin (r + 1)) (a : ℕ) :
    (∀ b, ((power (a + 1)).obj (H.directImage rationals p b)).obj (op ⊤)) →ₗ[ℚ] H.Block p a :=
  LinearMap.single ℚ _ 0 ∘ₗ LinearMap.piMap fun b =>
    pushSections (H.inclusion p) a ((power (b + 1)).map (cochainConstants _))

/-- The map from the resolutions of the constants, part by part. -/
theorem singularEquiv_constantSections (v : Sections (H.directImage rationals))
    (i : Fin (r + 1) × ℕ) : H.singularEquiv (H.constantSections v) i =
      H.columnMap i.1 i.2 (H.sectionsEquiv (H.directImage rationals) v i) := by
  funext q
  rcases q with _ | q <;> rfl

variable {H} in
/-- The map from the resolutions of the constants respects the bound on the degrees. -/
theorem constantSections_mem {m : ℤ} {v : Sections (H.directImage rationals)}
    (hv : v ∈ sectionTruncation (H.directImageDifferential rationals) m) :
    H.constantSections v ∈ H.singularLow m := by
  intro q p a b h
  rcases q with _ | q
  · exact (congrArg (((power (a + 1)).map ((Presheaf.pushforward _ (H.inclusion p)).map
      ((power (b + 1)).map (cochainConstants _)))).app (op ⊤)).hom
        ((mem_sectionTruncation_iff.1 hv p a b).2 (by simpa using h))).trans (map_zero _)
  · rfl

/-- On each part the map from the resolutions of the constants is a quasi-isomorphism. -/
theorem isQuasiIsoOn_columnMap (p : Fin (r + 1)) (a : ℕ) :
    IsQuasiIsoOn (k := ℚ) (partD (H.directImageDifferential rationals) p a) (H.blockD p a)
      (H.columnMap p a) ⊤ ⊤ :=
  isQuasiIsoOn_constants (j := H.inclusion p) (a := a)
    fun _ _ hx => exists_contractible_openPart H p hx

/-- The map of the constants respects the truncations. -/
theorem constantSections_mem_singularTruncation {m : ℤ} {v : Sections (H.directImage rationals)}
    (hv : v ∈ sectionTruncation (H.directImageDifferential rationals) m) :
    H.constantSections v ∈ H.singularTruncation m :=
  ⟨constantSections_mem hv,
    (congrArg (· ∈ H.singularLow m) (H.constantSections_coefficientCoboundary v)).mp
      (constantSections_mem (H.coefficientCoboundary_mem_sectionTruncation rationals hv))⟩

/-- **The singular cochains resolve the constants**, and so do the truncations. -/
theorem isQuasiIsoOn_constantSections (m : ℤ) :
    IsQuasiIsoOn (H.coefficientCoboundary rationals) H.singularSectionsCoboundary
      H.constantSections (sectionTruncation (H.directImageDifferential rationals) m)
      (H.singularTruncation m) :=
  isQuasiIsoOn_of_blocks (H.sectionsEquiv (H.directImage rationals)) H.singularEquiv
    (d := fun i => partD (H.directImageDifferential rationals) i.1 i.2)
    (d' := fun i => H.blockD i.1 i.2) (g := fun i => H.columnMap i.1 i.2)
    (fun _ => mem_sectionTruncation_iff_truncated) (fun _ => H.mem_singularTruncation_iff)
    (H.coefficientCoboundary_coefficientCoboundary rationals)
    H.singularSectionsCoboundary_singularSectionsCoboundary
    H.constantSections_coefficientCoboundary sectionsEquiv_totalCoboundary
    H.singularEquiv_singularSectionsCoboundary H.singularEquiv_constantSections
    (fun _ hv => H.coefficientCoboundary_mem_sectionTruncation rationals hv)
    (fun _ hy => H.singularSectionsCoboundary_mem hy)
    (fun _ hv => H.constantSections_mem_singularTruncation hv)
    fun i => isQuasiIsoOn_truncated_rows (H.isQuasiIsoOn_columnMap i.1 i.2) _

end FurtherNotions.CompactifiedHypercovering

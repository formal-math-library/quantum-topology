import Canon.Lemmas.CobordismProgram.SpectrumMaps.Extension
import Canon.CobordismProgram.SpectrumMappingSpace
import Canon.Lemmas.HigherCat.Anodyne

/-!
# Families of coherent maps of spectra

The conditions on a family of coherent maps read on simplices, restriction along a map of the
source, and the extension of families: along a monomorphism of spectra, a family on the source and
a family with smaller parameters on the target that agree extend to one family, for a target with
Kan levels, when the monomorphism is a weak equivalence at every level or the inclusion of the
parameters is one.

## Main definitions

* `CobordismProgram.CoherentSpectrumMap.ofApply`: a family from conditions on simplices.
* `CobordismProgram.CoherentSpectrumMap.source`: restriction along a map of the source.

## Main statements

* `CobordismProgram.CoherentSpectrumMap.exists_extension`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

namespace CobordismProgram

/-- The degenerate simplex of `Δ[1]` at a vertex. -/
def intervalEnd (i : Fin 2) (k : SimplexCategoryᵒᵖ) : (Δ[1] : SSet.{u}).obj k :=
  (SSet.const (X := (Δ[0] : SSet.{u})) (SSet.stdSimplex.obj₀Equiv.symm i)).app k
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const k.unop ⦋0⦌ 0))

/-- The ends are natural. -/
theorem intervalEnd_map (i : Fin 2) {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) :
    (Δ[1] : SSet.{u}).map θ (intervalEnd i k) = intervalEnd i l :=
  rfl

/-- An end lies in the boundary. -/
theorem intervalEnd_mem_boundary (i : Fin 2) (k : SimplexCategoryᵒᵖ) :
    intervalEnd.{u} i k ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj k := fun h => by
  obtain ⟨a, ha⟩ := h 0
  obtain ⟨b, hb⟩ := h 1
  exact absurd ((show (0 : Fin 2) = i from ha.symm.trans rfl).trans
    ((show (1 : Fin 2) = i from hb.symm.trans rfl).symm)) (by decide)

/-- A simplex of the boundary of `Δ[1]` is an end. -/
theorem exists_eq_intervalEnd {k : SimplexCategoryᵒᵖ} {e : (Δ[1] : SSet.{u}).obj k}
    (he : e ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj k) : ∃ i, e = intervalEnd i k := by
  refine ⟨SSet.stdSimplex.asOrderHom e 0, SSet.stdSimplex.objEquiv.injective
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_)))⟩
  exact boundaryOne_asOrderHom_eq ⟨e, he⟩ a 0

/-- The two ends differ. -/
theorem intervalEnd_injective {i j : Fin 2} {k : SimplexCategoryᵒᵖ}
    (h : intervalEnd.{u} i k = intervalEnd j k) : i = j :=
  congrArg (fun e => SSet.stdSimplex.asOrderHom e 0) h

namespace CoherentSpectrumMap

variable {E E' F : SSet.Spectrum.{u}} {K L : SSet.{u}}

/-- The base point in every degree. -/
abbrev baseAt (F : SSet.Spectrum.{u}) (n : ℕ) (k : SimplexCategoryᵒᵖ) : (F.X n).obj k :=
  (F.base n).app k PUnit.unit

/-- The maps of the levels keep the base points. -/
theorem app_base_apply (f : CoherentSpectrumMap E F K) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (κ : K.obj k) : (f.app n).app k (baseAt E n k, κ) = baseAt F n k :=
  congrArg (fun t => t.app k (PUnit.unit, κ)) (f.app_base n)

/-- At the start the homotopy is the map of the next level after suspension. -/
theorem homotopy_zero_apply (f : CoherentSpectrumMap E F K) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (x : (E.X n).obj k) (κ : K.obj k) (e : (Δ[1] : SSet.{u}).obj k) :
    (f.homotopy n).app k (((x, κ), e), intervalEnd 0 k) =
      (f.app (n + 1)).app k ((E.σ n).app k (x, e), κ) :=
  congrArg (fun t => t.app k ((x, κ), e)) (f.homotopy_zero n)

/-- At the end the homotopy is the suspended map of the level. -/
theorem homotopy_one_apply (f : CoherentSpectrumMap E F K) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (x : (E.X n).obj k) (κ : K.obj k) (e : (Δ[1] : SSet.{u}).obj k) :
    (f.homotopy n).app k (((x, κ), e), intervalEnd 1 k) =
      (F.σ n).app k ((f.app n).app k (x, κ), e) :=
  congrArg (fun t => t.app k ((x, κ), e)) (f.homotopy_one n)

/-- The homotopies keep the base points. -/
theorem homotopy_base_apply (f : CoherentSpectrumMap E F K) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (κ : K.obj k) (e h : (Δ[1] : SSet.{u}).obj k) :
    (f.homotopy n).app k (((baseAt E n k, κ), e), h) = baseAt F (n + 1) k :=
  congrArg (fun t => t.app k (((PUnit.unit, κ), e), h)) (f.homotopy_base n)

/-- The homotopies are constant on the boundary of the suspension coordinate. -/
theorem homotopy_boundary_apply (f : CoherentSpectrumMap E F K) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (x : (E.X n).obj k) (κ : K.obj k) {e : (Δ[1] : SSet.{u}).obj k}
    (he : e ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj k) (h : (Δ[1] : SSet.{u}).obj k) :
    (f.homotopy n).app k (((x, κ), e), h) = baseAt F (n + 1) k :=
  congrArg (fun t => t.app k (((x, κ), ⟨e, he⟩), h)) (f.homotopy_boundary n)

/-- The suspended base point is the base point. -/
theorem σ_base_apply (F : SSet.Spectrum.{u}) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (e : (Δ[1] : SSet.{u}).obj k) : (F.σ n).app k (baseAt F n k, e) = baseAt F (n + 1) k :=
  congrArg (fun t => t.app k (PUnit.unit, e)) (F.σ_base n)

/-- The suspension is constant on the boundary of the interval. -/
theorem σ_boundary_apply (F : SSet.Spectrum.{u}) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (x : (F.X n).obj k) {e : (Δ[1] : SSet.{u}).obj k}
    (he : e ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj k) :
    (F.σ n).app k (x, e) = baseAt F (n + 1) k :=
  congrArg (fun t => t.app k (x, ⟨e, he⟩)) (F.σ_boundary n)

/-- A family given by maps that satisfy the conditions on simplices. -/
noncomputable def ofApply (app : ∀ n, E.X n ⊗ K ⟶ F.X n)
    (homotopy : ∀ n, ((E.X n ⊗ K) ⊗ Δ[1]) ⊗ Δ[1] ⟶ F.X (n + 1))
    (h_base : ∀ n k (κ : K.obj k), (app n).app k (baseAt E n k, κ) = baseAt F n k)
    (h_zero : ∀ n k x (κ : K.obj k) e, (homotopy n).app k (((x, κ), e), intervalEnd 0 k) =
      (app (n + 1)).app k ((E.σ n).app k (x, e), κ))
    (h_one : ∀ n k x (κ : K.obj k) e, (homotopy n).app k (((x, κ), e), intervalEnd 1 k) =
      (F.σ n).app k ((app n).app k (x, κ), e))
    (h_point : ∀ n k (κ : K.obj k) e h,
      (homotopy n).app k (((baseAt E n k, κ), e), h) = baseAt F (n + 1) k)
    (h_boundary : ∀ n k x (κ : K.obj k) e h,
      e ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj k →
        (homotopy n).app k (((x, κ), e), h) = baseAt F (n + 1) k) :
    CoherentSpectrumMap E F K where
  app := app
  app_base n := by ext k ⟨_, κ⟩; exact h_base n k κ
  homotopy := homotopy
  homotopy_zero n := by ext k ⟨⟨x, κ⟩, e⟩; exact h_zero n k x κ e
  homotopy_one n := by ext k ⟨⟨x, κ⟩, e⟩; exact h_one n k x κ e
  homotopy_base n := by ext k ⟨⟨⟨_, κ⟩, e⟩, h⟩; exact h_point n k κ e h
  homotopy_boundary n := by ext k ⟨⟨⟨x, κ⟩, e⟩, h⟩; exact h_boundary n k x κ e.1 h e.2

/-- A map of spectra keeps base points. -/
theorem hom_base_apply (g : E ⟶ E') (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    (g.app n).app k (baseAt E n k) = baseAt E' n k :=
  congrArg (fun t => t.app k PUnit.unit) (g.base n)

/-- A map of spectra commutes with suspension. -/
theorem hom_σ_apply (g : E ⟶ E') (n : ℕ) (k : SimplexCategoryᵒᵖ) (x : (E.X n).obj k)
    (e : (Δ[1] : SSet.{u}).obj k) :
    (g.app (n + 1)).app k ((E.σ n).app k (x, e)) = (E'.σ n).app k ((g.app n).app k x, e) :=
  congrArg (fun t => t.app k (x, e)) (g.σ n)

/-- Restriction of a family along a map of the source. -/
noncomputable def source (g : E ⟶ E') (f : CoherentSpectrumMap E' F K) :
    CoherentSpectrumMap E F K :=
  ofApply (fun n => g.app n ▷ K ≫ f.app n)
    (fun n => g.app n ▷ K ▷ Δ[1] ▷ Δ[1] ≫ f.homotopy n)
    (fun n k κ => (congrArg (fun x => (f.app n).app k (x, κ)) (hom_base_apply g n k)).trans
      (app_base_apply f n k κ))
    (fun n k x κ e => (homotopy_zero_apply f n k _ κ e).trans
      (congrArg (fun y => (f.app (n + 1)).app k (y, κ)) (hom_σ_apply g n k x e).symm))
    (fun n k _ κ e => homotopy_one_apply f n k _ κ e)
    (fun n k κ e h => (congrArg (fun x => (f.homotopy n).app k (((x, κ), e), h))
      (hom_base_apply g n k)).trans (homotopy_base_apply f n k κ e h))
    fun n k _ κ _ h he => homotopy_boundary_apply f n k _ κ he h

/-- A map defined by relations extends along a weak equivalence. -/
theorem exists_extension_rel {Z Y : SSet.{u}} [SSet.KanComplex Y] {U : Z.Subcomplex}
    (hU : IsWeakEquivalence U.ι) (R : ∀ k, Z.obj k → Y.obj k → Prop)
    (hR : ∀ k z y y', R k z y → R k z y' → y = y')
    (hnat : ∀ {k l} (θ : k ⟶ l) z y, R k z y → R l (Z.map θ z) (Y.map θ y))
    (htot : ∀ k z, z ∈ U.obj k → ∃ y, R k z y) :
    ∃ l : Z ⟶ Y, ∀ k z y, z ∈ U.obj k → R k z y → l.app k z = y := by
  choose val hval using htot
  let g : (U : SSet.{u}) ⟶ Y :=
    { app := fun k => ↾fun w => val k w.1 w.2
      naturality := fun k l θ => by
        ext w
        exact hR _ _ _ _ (hval _ _ _) (hnat θ _ _ (hval k w.1 w.2)) }
  obtain ⟨l, hl⟩ := Extension.exists_extension U.ι hU g
  exact ⟨l, fun k z y hz hy =>
    (congrArg (fun t => t.app k ⟨z, hz⟩) hl).trans (hR _ _ _ _ (hval k z hz) hy)⟩

variable (i : E ⟶ E') (j : L ⟶ K) (a : CoherentSpectrumMap E F K)
  (b : CoherentSpectrumMap E' F L)

/-- The prescribed values of the maps of the levels. -/
inductive LevelRel (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    (E'.X n ⊗ K).obj k → (F.X n).obj k → Prop
  /-- Prescribed: given by the family on the source. -/
  | left (x : (E.X n).obj k) (κ : K.obj k) :
      LevelRel n k ((i.app n).app k x, κ) ((a.app n).app k (x, κ))
  /-- Prescribed: given by the family with smaller parameters. -/
  | right (x : (E'.X n).obj k) (κ : L.obj k) :
      LevelRel n k (x, j.app k κ) ((b.app n).app k (x, κ))

variable (f : ∀ m, E'.X m ⊗ K ⟶ F.X m)

/-- The prescribed values of the homotopies. -/
inductive HomotopyRel (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    (((E'.X n ⊗ K) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}).obj k → (F.X (n + 1)).obj k → Prop
  /-- Prescribed: given by the family on the source. -/
  | left (x : (E.X n).obj k) (κ : K.obj k) (e h : (Δ[1] : SSet.{u}).obj k) :
      HomotopyRel n k ((((i.app n).app k x, κ), e), h) ((a.homotopy n).app k (((x, κ), e), h))
  /-- Prescribed: given by the family with smaller parameters. -/
  | right (x : (E'.X n).obj k) (κ : L.obj k) (e h : (Δ[1] : SSet.{u}).obj k) :
      HomotopyRel n k (((x, j.app k κ), e), h) ((b.homotopy n).app k (((x, κ), e), h))
  /-- Prescribed: the base point over the ends of the circle. -/
  | side (x : (E'.X n).obj k) (κ : K.obj k) (e h : (Δ[1] : SSet.{u}).obj k)
      (he : e ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj k) :
      HomotopyRel n k (((x, κ), e), h) (baseAt F (n + 1) k)
  /-- Prescribed: the suspension followed by the next level. -/
  | zero (x : (E'.X n).obj k) (κ : K.obj k) (e : (Δ[1] : SSet.{u}).obj k) :
      HomotopyRel n k (((x, κ), e), intervalEnd 0 k)
        ((f (n + 1)).app k ((E'.σ n).app k (x, e), κ))
  /-- Prescribed: the level followed by the suspension. -/
  | one (x : (E'.X n).obj k) (κ : K.obj k) (e : (Δ[1] : SSet.{u}).obj k) :
      HomotopyRel n k (((x, κ), e), intervalEnd 1 k)
        ((F.σ n).app k ((f n).app k (x, κ), e))

variable [Mono j] (hi : ∀ m, Mono (i.app m)) (hab : source i b = a.precomp j)

omit [Mono j] in
include hab in
/-- The two prescribed families agree on the levels where both are given. -/
theorem compatible_app (n : ℕ) (k : SimplexCategoryᵒᵖ) (x : (E.X n).obj k) (κ : L.obj k) :
    (b.app n).app k ((i.app n).app k x, κ) = (a.app n).app k (x, j.app k κ) :=
  congrArg (fun c : CoherentSpectrumMap E F L => (c.app n).app k (x, κ)) hab

omit [Mono j] in
include hab in
/-- The two prescribed homotopies agree where both are given. -/
theorem compatible_homotopy (n : ℕ) (k : SimplexCategoryᵒᵖ) (x : (E.X n).obj k) (κ : L.obj k)
    (e h : (Δ[1] : SSet.{u}).obj k) :
    (b.homotopy n).app k ((((i.app n).app k x, κ), e), h) =
      (a.homotopy n).app k (((x, j.app k κ), e), h) :=
  congrArg (fun c : CoherentSpectrumMap E F L => (c.homotopy n).app k (((x, κ), e), h)) hab

include hi hab in
/-- A simplex of a level has at most one prescribed value. -/
theorem levelRel_unique (n : ℕ) (k : SimplexCategoryᵒᵖ) (z : (E'.X n ⊗ K).obj k)
    (y y' : (F.X n).obj k) (h : LevelRel i j a b n k z y) (h' : LevelRel i j a b n k z y') :
    y = y' := by
  have hi' := (mono_iff_injective ((i.app n).app k)).1 inferInstance
  have hj' := (mono_iff_injective (j.app k)).1 inferInstance
  cases h with
  | left x κ =>
    generalize hz : (((i.app n).app k x, κ) : (E'.X n ⊗ K).obj k) = z at h'
    cases h' with
    | left x' κ' =>
      obtain ⟨hx, rfl⟩ := Prod.ext_iff.1 hz
      rw [hi' hx]
    | right x' κ' =>
      have h₁ : (i.app n).app k x = x' := congrArg Prod.fst hz
      have h₂ : κ = j.app k κ' := congrArg Prod.snd hz
      subst h₁ h₂
      exact (compatible_app i j a b hab n k x κ').symm
  | right x κ =>
    generalize hz : ((x, j.app k κ) : (E'.X n ⊗ K).obj k) = z at h'
    cases h' with
    | left x' κ' =>
      have h₁ : x = (i.app n).app k x' := congrArg Prod.fst hz
      have h₂ : j.app k κ = κ' := congrArg Prod.snd hz
      subst h₁ h₂
      exact compatible_app i j a b hab n k x' κ
    | right x' κ' =>
      obtain ⟨rfl, hκ⟩ := Prod.ext_iff.1 hz
      rw [hj' hκ]

/-- Values of the maps of the levels that restrict as prescribed. -/
def LevelExtends : Prop :=
  ∀ m k z y, LevelRel i j a b m k z y → (f m).app k z = y

variable {f} (hf : LevelExtends i j a b f) (hbase : ∀ m k (κ : K.obj k),
  (f m).app k (baseAt E' m k, κ) = baseAt F m k)

omit [Mono j] in
include hf in
/-- The prescribed homotopy on the subspectrum starts at the extended map. -/
theorem zero_left (n : ℕ) (k : SimplexCategoryᵒᵖ) (x : (E.X n).obj k) (κ : K.obj k)
    (e : (Δ[1] : SSet.{u}).obj k) :
    (f (n + 1)).app k ((E'.σ n).app k ((i.app n).app k x, e), κ) =
      (a.homotopy n).app k (((x, κ), e), intervalEnd 0 k) := by
  rw [homotopy_zero_apply, ← hom_σ_apply]
  exact hf _ _ _ _ (.left _ κ)

omit [Mono j] in
include hf in
/-- The prescribed homotopy on the subspectrum ends at the suspended extended map. -/
theorem one_left (n : ℕ) (k : SimplexCategoryᵒᵖ) (x : (E.X n).obj k) (κ : K.obj k)
    (e : (Δ[1] : SSet.{u}).obj k) :
    (F.σ n).app k ((f n).app k ((i.app n).app k x, κ), e) =
      (a.homotopy n).app k (((x, κ), e), intervalEnd 1 k) := by
  rw [homotopy_one_apply, hf _ _ _ _ (.left x κ)]

omit [Mono j] in
include hf in
/-- The prescribed homotopy over the subparameters starts at the extended map. -/
theorem zero_right (n : ℕ) (k : SimplexCategoryᵒᵖ) (x : (E'.X n).obj k) (κ : L.obj k)
    (e : (Δ[1] : SSet.{u}).obj k) :
    (f (n + 1)).app k ((E'.σ n).app k (x, e), j.app k κ) =
      (b.homotopy n).app k (((x, κ), e), intervalEnd 0 k) := by
  rw [homotopy_zero_apply]
  exact hf _ _ _ _ (.right _ κ)

omit [Mono j] in
include hf in
/-- The prescribed homotopy over the subparameters ends at the suspended extended map. -/
theorem one_right (n : ℕ) (k : SimplexCategoryᵒᵖ) (x : (E'.X n).obj k) (κ : L.obj k)
    (e : (Δ[1] : SSet.{u}).obj k) :
    (F.σ n).app k ((f n).app k (x, j.app k κ), e) =
      (b.homotopy n).app k (((x, κ), e), intervalEnd 1 k) := by
  rw [homotopy_one_apply, hf _ _ _ _ (.right x κ)]

include hi hab hf hbase in
/-- A simplex of the domain of the homotopies has at most one prescribed value. -/
theorem homotopyRel_unique (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (z : (((E'.X n ⊗ K) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}).obj k) (y y' : (F.X (n + 1)).obj k)
    (h : HomotopyRel i j a b f n k z y) (h' : HomotopyRel i j a b f n k z y') : y = y' := by
  have hi' := (mono_iff_injective ((i.app n).app k)).1 inferInstance
  have hj' := (mono_iff_injective (j.app k)).1 inferInstance
  obtain ⟨⟨⟨z₁, z₂⟩, z₃⟩, z₄⟩ := z
  -- every prescribed value is that of the first clause that applies
  let canon : (F.X (n + 1)).obj k → Prop := fun v =>
    (∀ x, (i.app n).app k x = z₁ → v = (a.homotopy n).app k (((x, z₂), z₃), z₄)) ∧
    (∀ κ, j.app k κ = z₂ → v = (b.homotopy n).app k (((z₁, κ), z₃), z₄)) ∧
    (z₃ ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj k → v = baseAt F (n + 1) k) ∧
    (z₄ = intervalEnd 0 k → v = (f (n + 1)).app k ((E'.σ n).app k (z₁, z₃), z₂)) ∧
    (z₄ = intervalEnd 1 k → v = (F.σ n).app k ((f n).app k (z₁, z₂), z₃))
  have key : ∀ v, HomotopyRel i j a b f n k (((z₁, z₂), z₃), z₄) v → canon v := by
    intro v hv
    cases hv with
    | left x =>
      refine ⟨fun x' hx => by rw [hi' hx], fun κ hκ => ?_, fun he => ?_, fun h0 => ?_,
        fun h1 => ?_⟩
      · subst hκ
        exact (compatible_homotopy i j a b hab n k x κ z₃ z₄).symm
      · exact homotopy_boundary_apply a n k x z₂ he z₄
      · subst h0
        exact (zero_left i j a b hf n k x z₂ z₃).symm
      · subst h1
        exact (one_left i j a b hf n k x z₂ z₃).symm
    | right x κ =>
      refine ⟨fun x' hx => ?_, fun κ' hκ => by rw [hj' hκ], fun he => ?_, fun h0 => ?_,
        fun h1 => ?_⟩
      · subst hx
        exact compatible_homotopy i j a b hab n k x' κ z₃ z₄
      · exact homotopy_boundary_apply b n k z₁ κ he z₄
      · subst h0
        exact (zero_right i j a b hf n k z₁ κ z₃).symm
      · subst h1
        exact (one_right i j a b hf n k z₁ κ z₃).symm
    | side _ _ _ _ he =>
      refine ⟨fun x hx => ?_, fun κ hκ => ?_, fun _ => rfl, fun _ => ?_, fun _ => ?_⟩
      · exact (homotopy_boundary_apply a n k x z₂ he z₄).symm
      · exact (homotopy_boundary_apply b n k z₁ κ he z₄).symm
      · rw [σ_boundary_apply E' n k z₁ he]
        exact (hbase _ _ _).symm
      · exact (σ_boundary_apply F n k _ he).symm
    | zero =>
      refine ⟨fun x hx => ?_, fun κ hκ => ?_, fun he => ?_, fun _ => rfl, fun h1 => ?_⟩
      · subst hx
        exact zero_left i j a b hf n k x z₂ z₃
      · subst hκ
        exact zero_right i j a b hf n k z₁ κ z₃
      · rw [σ_boundary_apply E' n k z₁ he]
        exact hbase _ _ _
      · exact absurd (intervalEnd_injective h1) (by decide)
    | one =>
      refine ⟨fun x hx => ?_, fun κ hκ => ?_, fun he => σ_boundary_apply F n k _ he,
        fun h0 => ?_, fun _ => rfl⟩
      · subst hx
        exact one_left i j a b hf n k x z₂ z₃
      · subst hκ
        exact one_right i j a b hf n k z₁ κ z₃
      · exact absurd (intervalEnd_injective h0) (by decide)
  obtain ⟨k₁, k₂, k₃, k₄, k₅⟩ := key y h
  cases h' with
  | left x => exact k₁ x rfl
  | right x κ => exact k₂ κ rfl
  | side _ _ _ _ he => exact k₃ he
  | zero => exact k₄ rfl
  | one => exact k₅ rfl

omit [Mono j] in
/-- The prescribed values on the levels are natural. -/
theorem levelRel_map {n : ℕ} {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) (z : (E'.X n ⊗ K).obj k)
    (y : (F.X n).obj k) (h : LevelRel i j a b n k z y) :
    LevelRel i j a b n l ((E'.X n ⊗ K).map θ z) ((F.X n).map θ y) := by
  cases h with
  | left x κ =>
    show LevelRel i j a b n l ((E'.X n).map θ ((i.app n).app k x), K.map θ κ) _
    rw [← NatTrans.naturality_apply (i.app n) θ x,
      ← NatTrans.naturality_apply (a.app n) θ ((x, κ) : (E.X n ⊗ K).obj k)]
    exact .left _ _
  | right x κ =>
    show LevelRel i j a b n l ((E'.X n).map θ x, K.map θ (j.app k κ)) _
    rw [← NatTrans.naturality_apply j θ κ,
      ← NatTrans.naturality_apply (b.app n) θ ((x, κ) : (E'.X n ⊗ L).obj k)]
    exact .right _ _

omit [Mono j] in
/-- The prescribed values of the homotopies are natural. -/
theorem homotopyRel_map {n : ℕ} {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l)
    (z : (((E'.X n ⊗ K) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}).obj k)
    (y : (F.X (n + 1)).obj k) (h : HomotopyRel i j a b f n k z y) :
    HomotopyRel i j a b f n l ((((E'.X n ⊗ K) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}).map θ z)
      ((F.X (n + 1)).map θ y) := by
  cases h with
  | left x κ e t =>
    show HomotopyRel i j a b f n l ((((E'.X n).map θ ((i.app n).app k x), K.map θ κ),
      (Δ[1] : SSet.{u}).map θ e), (Δ[1] : SSet.{u}).map θ t) _
    rw [← NatTrans.naturality_apply (i.app n) θ x, ← NatTrans.naturality_apply (a.homotopy n) θ
      ((((x, κ), e), t) : (((E.X n ⊗ K) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}).obj k)]
    exact .left _ _ _ _
  | right x κ e t =>
    show HomotopyRel i j a b f n l ((((E'.X n).map θ x, K.map θ (j.app k κ)),
      (Δ[1] : SSet.{u}).map θ e), (Δ[1] : SSet.{u}).map θ t) _
    rw [← NatTrans.naturality_apply j θ κ, ← NatTrans.naturality_apply (b.homotopy n) θ
      ((((x, κ), e), t) : (((E'.X n ⊗ L) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}).obj k)]
    exact .right _ _ _ _
  | side x κ e t he =>
    rw [← NatTrans.naturality_apply (F.base (n + 1)) θ PUnit.unit]
    exact .side _ _ _ _ ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map θ he)
  | zero x κ e =>
    rw [← NatTrans.naturality_apply (f (n + 1)) θ
      (((E'.σ n).app k (x, e), κ) : (E'.X (n + 1) ⊗ K).obj k)]
    show HomotopyRel i j a b f n l ((((E'.X n).map θ x, K.map θ κ), (Δ[1] : SSet.{u}).map θ e),
      intervalEnd 0 l) ((f (n + 1)).app l ((E'.X (n + 1)).map θ ((E'.σ n).app k (x, e)), K.map θ κ))
    rw [← NatTrans.naturality_apply (E'.σ n) θ ((x, e) : (E'.X n ⊗ Δ[1]).obj k)]
    exact .zero _ _ _
  | one x κ e =>
    rw [← NatTrans.naturality_apply (F.σ n) θ
      (((f n).app k (x, κ), e) : (F.X n ⊗ Δ[1]).obj k)]
    show HomotopyRel i j a b f n l ((((E'.X n).map θ x, K.map θ κ), (Δ[1] : SSet.{u}).map θ e),
      intervalEnd 1 l)
      ((F.σ n).app l ((F.X n).map θ ((f n).app k (x, κ)), (Δ[1] : SSet.{u}).map θ e))
    rw [← NatTrans.naturality_apply (f n) θ ((x, κ) : (E'.X n ⊗ K).obj k)]
    exact .one _ _ _

omit [Mono j] in
/-- The range of a monomorphism which is a weak equivalence includes by one. -/
theorem isWeakEquivalence_range_ι {A B : SSet.{u}} (g : A ⟶ B) [Mono g]
    (hg : IsWeakEquivalence g) : IsWeakEquivalence (SSet.Subcomplex.range g).ι := by
  have : IsIso (SSet.Subcomplex.toRange g) := inferInstance
  exact (isWeakEquivalence_of_isIso (SSet.Subcomplex.toRange g)).of_comp_left
    (by rwa [SSet.Subcomplex.toRange_ι])

include hi hab in
/-- **Extension of coherent families** along a monomorphism of spectra, when it is a level weak
equivalence or the inclusion of the parameters is a weak equivalence. -/
theorem exists_extension (hwe : (∀ m, IsWeakEquivalence (i.app m)) ∨ IsWeakEquivalence j)
    (hF : ∀ m, SSet.KanComplex (F.X m)) :
    ∃ c : CoherentSpectrumMap E' F K, source i c = a ∧ c.precomp j = b := by
  have hU : ∀ n, IsWeakEquivalence
      ((SSet.Subcomplex.range (i.app n)).unionProd (SSet.Subcomplex.range j)).ι := fun n => by
    rcases hwe with h | h
    · exact (isWeakEquivalence_range_ι (i.app n) (h n)).unionProd_ι _
    · exact Extension.isWeakEquivalence_unionProd_right _ (isWeakEquivalence_range_ι j h)
  have hf₀ : ∀ n, ∃ l : E'.X n ⊗ K ⟶ F.X n, ∀ k z y,
      z ∈ ((SSet.Subcomplex.range (i.app n)).unionProd (SSet.Subcomplex.range j)).obj k →
        LevelRel i j a b n k z y → l.app k z = y := fun n => by
    have := hF n
    refine exists_extension_rel (hU n) _ (levelRel_unique i j a b hi hab n)
      (fun θ z y h => levelRel_map i j a b θ z y h) fun k z hz => ?_
    obtain ⟨z₁, z₂⟩ := z
    rcases (SSet.Subcomplex.mem_unionProd_iff _ _ _).1 hz with ⟨κ, hκ⟩ | ⟨x, hx⟩
    · exact ⟨_, hκ ▸ LevelRel.right z₁ κ⟩
    · exact ⟨_, hx ▸ LevelRel.left x z₂⟩
  choose f hf' using hf₀
  have hf : LevelExtends i j a b f := fun m k z y h =>
    hf' m k z y ((SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (by
      cases h with
      | left x κ => exact Or.inr ⟨x, rfl⟩
      | right x κ => exact Or.inl ⟨κ, rfl⟩)) h
  have hbase : ∀ m k (κ : K.obj k), (f m).app k (baseAt E' m k, κ) = baseAt F m k :=
    fun m k κ => (congrArg (fun x => (f m).app k (x, κ)) (hom_base_apply i m k).symm).trans
      ((hf m k _ _ (.left (baseAt E m k) κ)).trans (app_base_apply a m k κ))
  let U : ∀ n, (((E'.X n ⊗ K) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}).Subcomplex := fun n =>
    ((((SSet.Subcomplex.range (i.app n)).unionProd (SSet.Subcomplex.range j)).unionProd
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex))).unionProd
        (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  have hH₀ : ∀ n, ∃ H : ((E'.X n ⊗ K) ⊗ Δ[1]) ⊗ Δ[1] ⟶ F.X (n + 1), ∀ k z y,
      z ∈ (U n).obj k → HomotopyRel i j a b f n k z y → H.app k z = y := fun n => by
    have := hF (n + 1)
    refine exists_extension_rel (((hU n).unionProd_ι _).unionProd_ι _) _
      (homotopyRel_unique i j a b hi hab hf hbase n)
      (fun θ z y h => homotopyRel_map i j a b θ z y h) fun k z hz => ?_
    obtain ⟨⟨⟨z₁, z₂⟩, z₃⟩, z₄⟩ := z
    rcases (SSet.Subcomplex.mem_unionProd_iff _ _ _).1 hz with h | h
    · obtain ⟨t, rfl⟩ := exists_eq_intervalEnd h
      fin_cases t
      exacts [⟨_, .zero z₁ z₂ z₃⟩, ⟨_, .one z₁ z₂ z₃⟩]
    rcases (SSet.Subcomplex.mem_unionProd_iff _ _ _).1 h with h | h
    · exact ⟨_, .side z₁ z₂ z₃ z₄ h⟩
    rcases (SSet.Subcomplex.mem_unionProd_iff _ _ _).1 h with ⟨κ, hκ⟩ | ⟨x, hx⟩
    · exact ⟨_, hκ ▸ HomotopyRel.right z₁ κ z₃ z₄⟩
    · exact ⟨_, hx ▸ HomotopyRel.left x z₂ z₃ z₄⟩
  choose H hH' using hH₀
  have hH : ∀ n k z y, HomotopyRel i j a b f n k z y → (H n).app k z = y := fun n k z y h => by
    refine hH' n k z y ((SSet.Subcomplex.mem_unionProd_iff _ _ _).2 ?_) h
    cases h with
    | left x κ e t =>
      exact Or.inr ((SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr
        ((SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ⟨x, rfl⟩))))
    | right x κ e t =>
      exact Or.inr ((SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr
        ((SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ⟨κ, rfl⟩))))
    | side x κ e t he =>
      exact Or.inr ((SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl he))
    | zero => exact Or.inl (intervalEnd_mem_boundary 0 k)
    | one => exact Or.inl (intervalEnd_mem_boundary 1 k)
  refine ⟨ofApply f H hbase (fun n k x κ e => hH n k _ _ (.zero x κ e))
    (fun n k x κ e => hH n k _ _ (.one x κ e))
    (fun n k κ e t => (congrArg (fun x => (H n).app k (((x, κ), e), t))
      (hom_base_apply i n k).symm).trans ((hH n k _ _ (.left (baseAt E n k) κ e t)).trans
        (homotopy_base_apply a n k κ e t)))
    fun n k x κ e t he => hH n k _ _ (.side x κ e t he), ?_, ?_⟩
  · refine CoherentSpectrumMap.ext (funext fun n => ?_) (funext fun n => ?_)
    · ext k ⟨x, κ⟩
      exact hf n k _ _ (.left x κ)
    · ext k ⟨⟨⟨x, κ⟩, e⟩, t⟩
      exact hH n k _ _ (.left x κ e t)
  · refine CoherentSpectrumMap.ext (funext fun n => ?_) (funext fun n => ?_)
    · ext k ⟨x, κ⟩
      exact hf n k _ _ (.right x κ)
    · ext k ⟨⟨⟨x, κ⟩, e⟩, t⟩
      exact hH n k _ _ (.right x κ e t)

end CoherentSpectrumMap

end CobordismProgram

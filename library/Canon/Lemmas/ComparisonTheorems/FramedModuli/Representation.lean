/-
Framed local systems on a punctured surface as framed representations of its fundamental group.
-/
import Canon.Lemmas.FockGoncharov.ModuliLimit

/-!
# Framed representations

On a punctured surface a framed local system is, up to isomorphism, a homomorphism from the
fundamental group to `PGL_m(ℂ)` with a flag for each puncture that is fixed by the loops round it,
up to the action of `PGL_m(ℂ)`.

## Main definitions and statements

* `ComparisonTheorems.FramedModuli.Discs`: a disc about each puncture, joined to the base point.
* `ComparisonTheorems.FramedModuli.FramedRep`: framed representations.
* `ComparisonTheorems.FramedModuli.IsRepOf`: the framed representation of a framed local system.
* `ComparisonTheorems.FramedModuli.existsUnique_isRepOf`: each system has exactly one.
* `ComparisonTheorems.FramedModuli.exists_isRepOf_eq`: every framed representation occurs.
* `ComparisonTheorems.FramedModuli.isIsomorphic_iff`: systems are isomorphic exactly when their framed
  representations differ by an element of `PGL_m(ℂ)`.
-/

open CategoryTheory Filter Topology FockGoncharov
open scoped MatrixGroups

noncomputable section

namespace ComparisonTheorems.FramedModuli

universe u

variable {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M} {x₀ : ↥((P : Set M)ᶜ)}

/-! ### Transport -/

section Transport

variable {X G : Type*} [TopologicalSpace X] [Group G] (ρ : FundamentalGroupoid X ⥤ SingleObj G)

/-- The transport along two paths in a row is the product of their transports. -/
theorem transport_trans {x y z : X} (γ : Path x y) (δ : Path y z) :
    transport ρ (γ.trans δ) = transport ρ δ * transport ρ γ :=
  ρ.map_comp (FundamentalGroupoid.fromPath ⟦γ⟧) (FundamentalGroupoid.fromPath ⟦δ⟧)

/-- The transport along a constant path is trivial. -/
theorem transport_refl (x : X) : transport ρ (Path.refl x) = 1 :=
  ρ.map_id ⟨x⟩

/-- Homotopic paths have the same transport. -/
theorem transport_eq_of_homotopic {x y : X} {γ δ : Path x y} (h : γ.Homotopic δ) :
    transport ρ γ = transport ρ δ :=
  congrArg (fun c => ρ.map (FundamentalGroupoid.fromPath c)) (Quotient.sound h)

/-- The transport along a path run backwards is the inverse. -/
theorem transport_symm {x y : X} (γ : Path x y) : transport ρ γ.symm = (transport ρ γ)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← transport_trans, ← transport_refl ρ x]
  exact transport_eq_of_homotopic ρ ⟨(Path.Homotopy.reflTransSymm γ).symm⟩

end Transport

/-- A path made of two paths in a set stays in it. -/
theorem trans_mem {U : Set M} {x y z : ↥((P : Set M)ᶜ)} {γ : Path x y} {δ : Path y z}
    (hγ : ∀ t, (γ t : M) ∈ U) (hδ : ∀ t, (δ t : M) ∈ U) (t : unitInterval) :
    (γ.trans δ t : M) ∈ U := by
  have h : γ.trans δ t ∈ Set.range (γ.trans δ) := ⟨t, rfl⟩
  rw [Path.trans_range] at h
  rcases h with ⟨s, hs⟩ | ⟨s, hs⟩
  · exact hs ▸ hγ s
  · exact hs ▸ hδ s

/-! ### Framed representations -/

/-- A neighbourhood of each puncture `p` that can be shrunk into smaller ones like a disc, with a
point in it and a path from the base point `x₀` to this point. -/
structure Discs (P : Finset M) (x₀ : ↥((P : Set M)ᶜ)) where
  /-- The neighbourhoods. -/
  disc : P → Set M
  disc_mem (p : P) : disc p ∈ 𝓝 (p : M)
  /-- A point in each. -/
  base : P → ↥((P : Set M)ᶜ)
  /-- A path from `x₀` to this point. -/
  arc (p : P) : Path x₀ (base p)
  neBot (p : P) : NeBot (comap (Subtype.val : ↥((P : Set M)ᶜ) → M) (𝓝 (p : M)))
  joined (p : P) (x : ↥((P : Set M)ᶜ)) : (x : M) ∈ disc p →
    ∃ γ : Path (base p) x, ∀ t, (γ t : M) ∈ disc p
  shrink (p : P) : ∀ V ∈ 𝓝 (p : M), ∃ W ∈ 𝓝 (p : M), ∀ (x y : ↥((P : Set M)ᶜ))
    (γ : Path x y), (x : M) ∈ W → (y : M) ∈ W → (∀ t, (γ t : M) ∈ disc p) →
      ∃ γ' : Path x y, (∀ t, (γ' t : M) ∈ V) ∧ γ.Homotopic γ'

/-- A **framed representation**: a homomorphism from the fundamental group at `x₀` to `PGL_m(ℂ)` and
for each puncture a flag fixed by the loops that run to its disc, in it, and back. -/
@[ext]
structure FramedRep (D : Discs P x₀) (m : ℕ) where
  /-- The homomorphism. -/
  hom : FundamentalGroup ↥((P : Set M)ᶜ) x₀ →* PGL(m, ℂ)
  /-- The flags. -/
  flag : P → Flag ℂ m
  fixed (p : P) (δ : Path (D.base p) (D.base p)) : (∀ t, (δ t : M) ∈ D.disc p) →
    hom (FundamentalGroup.fromPath ⟦((D.arc p).trans δ).trans (D.arc p).symm⟧) • flag p = flag p

variable {D : Discs P x₀}

/-- `r` is the framed representation of `L`: its homomorphism is the monodromy, and its flags,
carried to points near the punctures, are the framing. -/
def IsRepOf (L : FramedLocalSystem ℂ m P) (r : FramedRep D m) : Prop :=
  L.monodromy x₀ = r.hom ∧
    ∀ p : P, ∀ᶠ z in comap Subtype.val (𝓝 (p : M)), ∀ γ : Path (D.base p) z,
      (∀ t, (γ t : M) ∈ D.disc p) →
        L.flag p z = transport L.localSystem ((D.arc p).trans γ) • r.flag p

/-- Where the framing is flat, its flags near the puncture come from one flag at the base point of
the disc. -/
theorem exists_flag_eq (D : Discs P x₀) (p : P) {U : Set M} (hU : U ∈ 𝓝 (p : M)) :
    ∃ W ∈ 𝓝 (p : M), ∀ L : FramedLocalSystem ℂ m P,
      (∀ (x y : ↥((P : Set M)ᶜ)) (γ : Path x y), (∀ t, (γ t : M) ∈ U) →
        L.flag p y = transport L.localSystem γ • L.flag p x) →
      ∃ F : Flag ℂ m, ∀ z : ↥((P : Set M)ᶜ), (z : M) ∈ W → ∀ γ : Path (D.base p) z,
        (∀ t, (γ t : M) ∈ D.disc p) →
          L.flag p z = transport L.localSystem ((D.arc p).trans γ) • F := by
  obtain ⟨W, hW, hshrink⟩ := D.shrink p U hU
  refine ⟨W ∩ D.disc p, inter_mem hW (D.disc_mem p), fun L hflat => ?_⟩
  have := D.neBot p
  obtain ⟨w, hw⟩ := (this.nonempty_of_mem (preimage_mem_comap (inter_mem hW (D.disc_mem p))))
  obtain ⟨δ, hδ⟩ := D.joined p w hw.2
  refine ⟨(transport L.localSystem ((D.arc p).trans δ))⁻¹ • L.flag p w, fun z hz γ hγ => ?_⟩
  obtain ⟨ε, hε, hh⟩ := hshrink w z (δ.symm.trans γ) hw.1 hz.1 (trans_mem (fun t => hδ _) hγ)
  rw [hflat w z ε hε, ← transport_eq_of_homotopic _ hh, smul_smul, transport_trans, transport_trans,
    transport_trans, transport_symm]
  congr 1
  group

/-- Every framed local system has a framed representation. -/
theorem exists_isRepOf (D : Discs P x₀) (L : FramedLocalSystem ℂ m P) :
    ∃ r : FramedRep D m, IsRepOf L r := by
  have h : ∀ p : P, ∃ F : Flag ℂ m, ∀ᶠ z in comap Subtype.val (𝓝 (p : M)),
      ∀ γ : Path (D.base p) z, (∀ t, (γ t : M) ∈ D.disc p) →
        L.flag p z = transport L.localSystem ((D.arc p).trans γ) • F := fun p => by
    obtain ⟨U, hU, hflat⟩ := L.flag_flat p
    obtain ⟨W, hW, h⟩ := exists_flag_eq (m := m) D p hU
    obtain ⟨F, hF⟩ := h L hflat
    exact ⟨F, mem_of_superset (preimage_mem_comap hW) fun z hz => hF z hz⟩
  choose F hF using h
  refine ⟨⟨L.monodromy x₀, F, fun p δ hδ => ?_⟩, rfl, hF⟩
  have := D.neBot p
  obtain ⟨z, hz, hzD⟩ := ((hF p).and (preimage_mem_comap (D.disc_mem p))).exists
  obtain ⟨γ, hγ⟩ := D.joined p z hzD
  have h1 := hz γ hγ
  have h2 := hz (δ.trans γ) (trans_mem hδ hγ)
  rw [h1] at h2
  simp only [transport_trans, mul_smul, smul_left_cancel_iff] at h2
  show transport L.localSystem (((D.arc p).trans δ).trans (D.arc p).symm) • F p = F p
  simp only [transport_trans, transport_symm, mul_smul]
  rw [← h2, inv_smul_smul]

/-- It has one only. -/
theorem IsRepOf.eq {L : FramedLocalSystem ℂ m P} {r r' : FramedRep D m} (h : IsRepOf L r)
    (h' : IsRepOf L r') : r = r' := by
  refine FramedRep.ext (h.1.symm.trans h'.1) (funext fun p => ?_)
  have := D.neBot p
  obtain ⟨z, ⟨hz, hz'⟩, hzD⟩ :=
    (((h.2 p).and (h'.2 p)).and (preimage_mem_comap (D.disc_mem p))).exists
  obtain ⟨γ, hγ⟩ := D.joined p z hzD
  exact smul_left_cancel _ ((hz γ hγ).symm.trans (hz' γ hγ))

/-- Where the framing is flat, its flags near the puncture are those of the framed
representation. -/
theorem exists_nhds_flag_eq (D : Discs P x₀) (p : P) {U : Set M} (hU : U ∈ 𝓝 (p : M)) :
    ∃ W ∈ 𝓝 (p : M), ∀ (L : FramedLocalSystem ℂ m P) (r : FramedRep D m), IsRepOf L r →
      (∀ (x y : ↥((P : Set M)ᶜ)) (γ : Path x y), (∀ t, (γ t : M) ∈ U) →
        L.flag p y = transport L.localSystem γ • L.flag p x) →
      ∀ z : ↥((P : Set M)ᶜ), (z : M) ∈ W → ∀ γ : Path (D.base p) z,
        (∀ t, (γ t : M) ∈ D.disc p) →
          L.flag p z = transport L.localSystem ((D.arc p).trans γ) • r.flag p := by
  obtain ⟨W, hW, h⟩ := exists_flag_eq (m := m) D p hU
  refine ⟨W, hW, fun L r hr hflat z hz γ hγ => ?_⟩
  obtain ⟨F, hF⟩ := h L hflat
  have := D.neBot p
  obtain ⟨w, hw, hwW, hwD⟩ :=
    ((hr.2 p).and (preimage_mem_comap (inter_mem hW (D.disc_mem p)))).exists
  obtain ⟨δ, hδ⟩ := D.joined p w hwD
  rw [hF z hz γ hγ, smul_left_cancel _ ((hF w hwW δ hδ).symm.trans (hw δ hδ))]

/-- **Every framed local system has exactly one framed representation.** -/
theorem existsUnique_isRepOf (D : Discs P x₀) (L : FramedLocalSystem ℂ m P) :
    ∃! r : FramedRep D m, IsRepOf L r :=
  let ⟨r, hr⟩ := exists_isRepOf D L
  ⟨r, hr, fun _ h => h.eq hr⟩

/-! ### Isomorphism classes -/

/-- A path from the base point to each point. -/
def way [PathConnectedSpace ↥((P : Set M)ᶜ)] (x₀ x : ↥((P : Set M)ᶜ)) : Path x₀ x :=
  PathConnectedSpace.somePath x₀ x

/-- The action of `PGL_m(ℂ)` on framed representations. -/
instance : MulAction PGL(m, ℂ) (FramedRep D m) where
  smul a r :=
    { hom := (MulAut.conj a).toMonoidHom.comp r.hom
      flag := fun p => a • r.flag p
      fixed := fun p δ hδ => by
        show (a * r.hom _ * a⁻¹) • a • r.flag p = _
        rw [smul_smul, inv_mul_cancel_right, mul_smul, r.fixed p δ hδ] }
  one_smul r := FramedRep.ext (MonoidHom.ext fun γ => by
    show 1 * r.hom γ * 1⁻¹ = _
    simp) (funext fun p => one_smul _ _)
  mul_smul a b r := FramedRep.ext (MonoidHom.ext fun γ => by
    show a * b * r.hom γ * (a * b)⁻¹ = a * (b * r.hom γ * b⁻¹) * a⁻¹
    group) (funext fun p => mul_smul _ _ _)

/-- An element of `PGL_m(ℂ)` conjugates the values of a framed representation. -/
theorem smul_hom (a : PGL(m, ℂ)) (r : FramedRep D m)
    (γ : FundamentalGroup ↥((P : Set M)ᶜ) x₀) : (a • r).hom γ = a * r.hom γ * a⁻¹ :=
  rfl

/-- An element of `PGL_m(ℂ)` moves the flags of a framed representation. -/
theorem smul_flag (a : PGL(m, ℂ)) (r : FramedRep D m) (p : P) : (a • r).flag p = a • r.flag p :=
  rfl

/-- An isomorphism moves the framed representation by its value at the base point. -/
theorem IsRepOf.smul {L L' : FramedLocalSystem ℂ m P} {η : ↥((P : Set M)ᶜ) → PGL(m, ℂ)}
    {r : FramedRep D m} (h : IsRepOf L r) (hη : L.IsIsomorphism L' η) :
    IsRepOf L' (η x₀ • r) := by
  refine ⟨MonoidHom.ext fun γ => ?_, fun p => ?_⟩
  · rw [smul_hom, ← h.1]
    exact Quotient.inductionOn γ fun γ => hη.1 x₀ x₀ γ
  · filter_upwards [h.2 p, hη.2 p] with z hz hz' γ hγ
    rw [hz', hz γ hγ, hη.1, smul_flag, smul_smul, smul_smul, inv_mul_cancel_right]

variable [PathConnectedSpace ↥((P : Set M)ᶜ)]

/-- The transport of a system along a path, by its monodromy and the transports to its ends. -/
theorem transport_eq (L : FramedLocalSystem ℂ m P) {x y : ↥((P : Set M)ᶜ)} (γ : Path x y) :
    transport L.localSystem γ = transport L.localSystem (way x₀ y) *
      L.monodromy x₀ (FundamentalGroup.fromPath ⟦((way x₀ x).trans γ).trans (way x₀ y).symm⟧) *
        (transport L.localSystem (way x₀ x))⁻¹ := by
  show _ = _ * transport L.localSystem (((way x₀ x).trans γ).trans (way x₀ y).symm) * _
  simp only [transport_trans, transport_symm]
  group

/-- **Framed local systems are isomorphic exactly when their framed representations lie in one orbit
of `PGL_m(ℂ)`.** -/
theorem isIsomorphic_iff {L L' : FramedLocalSystem ℂ m P} {r r' : FramedRep D m}
    (h : IsRepOf L r) (h' : IsRepOf L' r') : L.IsIsomorphic L' ↔ ∃ a : PGL(m, ℂ), a • r = r' := by
  constructor
  · rintro ⟨η, hη⟩
    exact ⟨η x₀, (h.smul hη).eq h'⟩
  rintro ⟨a, rfl⟩
  have htr : ∀ (x y : ↥((P : Set M)ᶜ)) (γ : Path x y), transport L'.localSystem γ =
      transport L'.localSystem (way x₀ y) * a * (transport L.localSystem (way x₀ y))⁻¹ *
        transport L.localSystem γ *
          (transport L'.localSystem (way x₀ x) * a * (transport L.localSystem (way x₀ x))⁻¹)⁻¹ :=
    fun x y γ => by
      rw [transport_eq (x₀ := x₀) L' γ, transport_eq (x₀ := x₀) L γ, h'.1, smul_hom, h.1]
      group
  refine ⟨fun x => transport L'.localSystem (way x₀ x) * a *
    (transport L.localSystem (way x₀ x))⁻¹, htr, fun p => ?_⟩
  filter_upwards [h.2 p, h'.2 p, preimage_mem_comap (D.disc_mem p)] with z hz hz' hzD
  obtain ⟨γ, hγ⟩ := D.joined p z hzD
  have e : transport L'.localSystem (way x₀ x₀) * a * (transport L.localSystem (way x₀ x₀))⁻¹ =
      a := by
    have e' := DFunLike.congr_fun h'.1 (FundamentalGroup.fromPath ⟦way x₀ x₀⟧)
    rw [smul_hom, ← h.1] at e'
    rw [show transport L'.localSystem (way x₀ x₀) =
      a * transport L.localSystem (way x₀ x₀) * a⁻¹ from e']
    group
  rw [hz' γ hγ, hz γ hγ, smul_flag, htr, e, smul_smul, smul_smul, inv_mul_cancel_right]

/-! ### Systems with a given framed representation -/

/-- The loop that runs to `x`, along `f` to `y` and back. -/
def loopOf (x₀ : ↥((P : Set M)ᶜ)) {x y : FundamentalGroupoid ↥((P : Set M)ᶜ)} (f : x ⟶ y) :
    FundamentalGroup ↥((P : Set M)ᶜ) x₀ :=
  FundamentalGroupoid.fromPath ⟦way x₀ x.as⟧ ≫ f ≫ FundamentalGroupoid.fromPath ⟦(way x₀ y.as).symm⟧

/-- The loop of a constant path is trivial. -/
theorem loopOf_id (x : FundamentalGroupoid ↥((P : Set M)ᶜ)) : loopOf x₀ (𝟙 x) = 1 := by
  show FundamentalGroupoid.fromPath ⟦way x₀ x.as⟧ ≫ 𝟙 x ≫ _ = 𝟙 _
  rw [Category.id_comp]
  exact congrArg FundamentalGroupoid.fromPath
    (Quotient.sound ⟨(Path.Homotopy.reflTransSymm (way x₀ x.as)).symm⟩)

/-- The loop of a composite path is the product of the loops. -/
theorem loopOf_comp {x y z : FundamentalGroupoid ↥((P : Set M)ᶜ)} (f : x ⟶ y) (g : y ⟶ z) :
    loopOf x₀ (f ≫ g) = loopOf x₀ g * loopOf x₀ f := by
  have e : FundamentalGroupoid.fromPath ⟦(way x₀ y.as).symm⟧ ≫
      FundamentalGroupoid.fromPath ⟦way x₀ y.as⟧ = 𝟙 y :=
    congrArg FundamentalGroupoid.fromPath
      (Quotient.sound ⟨(Path.Homotopy.reflSymmTrans (way x₀ y.as)).symm⟩)
  show _ = loopOf x₀ f ≫ loopOf x₀ g
  simp only [loopOf, Category.assoc]
  rw [reassoc_of% e]

/-- The local system with the homomorphism `h` as its monodromy, in the trivialisation `τ`. -/
def systemOf (h : FundamentalGroup ↥((P : Set M)ᶜ) x₀ →* PGL(m, ℂ))
    (τ : ↥((P : Set M)ᶜ) → PGL(m, ℂ)) :
    FundamentalGroupoid ↥((P : Set M)ᶜ) ⥤ SingleObj PGL(m, ℂ) where
  obj _ := SingleObj.star _
  map {x y} f := τ y.as * h (loopOf x₀ f) * (τ x.as)⁻¹
  map_id x := by
    rw [loopOf_id, map_one, mul_one, mul_inv_cancel]
    rfl
  map_comp {x y z} f g := by
    rw [loopOf_comp, map_mul]
    show _ = τ z.as * h (loopOf x₀ g) * (τ y.as)⁻¹ * (τ y.as * h (loopOf x₀ f) * (τ x.as)⁻¹)
    group

/-- The transport of `systemOf h τ` along a path, by the value of `h` at the loop of this path. -/
theorem transport_systemOf (h : FundamentalGroup ↥((P : Set M)ᶜ) x₀ →* PGL(m, ℂ))
    (τ : ↥((P : Set M)ᶜ) → PGL(m, ℂ)) {x y : ↥((P : Set M)ᶜ)} (γ : Path x y) :
    transport (systemOf h τ) γ = τ y *
      h (FundamentalGroup.fromPath ⟦((way x₀ x).trans γ).trans (way x₀ y).symm⟧) * (τ x)⁻¹ := by
  have e : loopOf x₀ (FundamentalGroupoid.fromPath ⟦γ⟧) =
      FundamentalGroup.fromPath ⟦((way x₀ x).trans γ).trans (way x₀ y).symm⟧ :=
    (Category.assoc _ _ _).symm
  rw [← e]
  rfl

/-- The element of `PGL_m(ℂ)` by which the monodromy of `systemOf h τ` at the base point differs
from `h`. -/
def twist (h : FundamentalGroup ↥((P : Set M)ᶜ) x₀ →* PGL(m, ℂ))
    (τ : ↥((P : Set M)ᶜ) → PGL(m, ℂ)) : PGL(m, ℂ) :=
  τ x₀ * (h (FundamentalGroup.fromPath ⟦way x₀ x₀⟧))⁻¹

/-- The transport of `systemOf h τ` along a loop at the base point is the value of `h` there,
conjugated by `twist h τ`. -/
theorem transport_systemOf_loop (h : FundamentalGroup ↥((P : Set M)ᶜ) x₀ →* PGL(m, ℂ))
    (τ : ↥((P : Set M)ᶜ) → PGL(m, ℂ)) (γ : Path x₀ x₀) :
    transport (systemOf h τ) γ =
      twist h τ * h (FundamentalGroup.fromPath ⟦γ⟧) * (twist h τ)⁻¹ := by
  have e : FundamentalGroup.fromPath ⟦((way x₀ x₀).trans γ).trans (way x₀ x₀).symm⟧ =
      (FundamentalGroup.fromPath ⟦way x₀ x₀⟧)⁻¹ * FundamentalGroup.fromPath ⟦γ⟧ *
        FundamentalGroup.fromPath ⟦way x₀ x₀⟧ :=
    Category.assoc (FundamentalGroupoid.fromPath ⟦way x₀ x₀⟧) (FundamentalGroupoid.fromPath ⟦γ⟧)
      (FundamentalGroupoid.fromPath ⟦(way x₀ x₀).symm⟧)
  rw [transport_systemOf, e, map_mul, map_mul, map_inv, twist]
  group

omit [PathConnectedSpace ↥((P : Set M)ᶜ)] in
/-- Flags fixed by the loops in a disc are carried to its points in one way. -/
theorem transport_arc_smul {ρ : FundamentalGroupoid ↥((P : Set M)ᶜ) ⥤ SingleObj PGL(m, ℂ)}
    {p : P} {G : Flag ℂ m}
    (hG : ∀ (δ : Path (D.base p) (D.base p)), (∀ t, (δ t : M) ∈ D.disc p) →
      transport ρ (((D.arc p).trans δ).trans (D.arc p).symm) • G = G)
    {z : ↥((P : Set M)ᶜ)} {γ γ' : Path (D.base p) z} (hγ : ∀ t, (γ t : M) ∈ D.disc p)
    (hγ' : ∀ t, (γ' t : M) ∈ D.disc p) :
    transport ρ ((D.arc p).trans γ) • G = transport ρ ((D.arc p).trans γ') • G := by
  have h := hG (γ.trans γ'.symm) (trans_mem hγ fun t => hγ' _)
  nth_rw 2 [← h]
  simp only [transport_trans, transport_symm, smul_smul]
  congr 1
  group

open Classical in
/-- The framed local system with a given transport and given flags, brought to the discs along the
arcs. -/
def framedOf (D : Discs P x₀) (ρ : FundamentalGroupoid ↥((P : Set M)ᶜ) ⥤ SingleObj PGL(m, ℂ))
    (G : P → Flag ℂ m)
    (hG : ∀ (p : P) (δ : Path (D.base p) (D.base p)), (∀ t, (δ t : M) ∈ D.disc p) →
      transport ρ (((D.arc p).trans δ).trans (D.arc p).symm) • G p = G p) :
    FramedLocalSystem ℂ m P where
  localSystem := ρ
  flag p z := if h : (z : M) ∈ D.disc p then
    transport ρ ((D.arc p).trans (D.joined p z h).choose) • G p else G p
  flag_flat p := by
    refine ⟨D.disc p, D.disc_mem p, fun x y γ hγ => ?_⟩
    have hx : (x : M) ∈ D.disc p := by simpa using hγ 0
    have hy : (y : M) ∈ D.disc p := by simpa using hγ 1
    rw [dif_pos hx, dif_pos hy, transport_arc_smul (hG p) (D.joined p y hy).choose_spec
      (trans_mem (D.joined p x hx).choose_spec hγ)]
    simp only [transport_trans, mul_smul]

omit [PathConnectedSpace ↥((P : Set M)ᶜ)] in
/-- The flag of `framedOf D ρ G hG` at a point of the disc about `p` is the flag of `p`, brought
there along the arc and any path in the disc. -/
theorem flag_framedOf {ρ : FundamentalGroupoid ↥((P : Set M)ᶜ) ⥤ SingleObj PGL(m, ℂ)}
    {G : P → Flag ℂ m}
    (hG : ∀ (p : P) (δ : Path (D.base p) (D.base p)), (∀ t, (δ t : M) ∈ D.disc p) →
      transport ρ (((D.arc p).trans δ).trans (D.arc p).symm) • G p = G p)
    {p : P} {z : ↥((P : Set M)ᶜ)} {γ : Path (D.base p) z} (hγ : ∀ t, (γ t : M) ∈ D.disc p) :
    (framedOf D ρ G hG).flag p z = transport ρ ((D.arc p).trans γ) • G p := by
  have hz : (z : M) ∈ D.disc p := by simpa using hγ 1
  exact (dif_pos hz).trans (transport_arc_smul (hG p) (D.joined p z hz).choose_spec hγ)

/-- The framed local system of a framed representation, in the trivialisation `τ`. -/
def ofRep (r : FramedRep D m) (τ : ↥((P : Set M)ᶜ) → PGL(m, ℂ)) : FramedLocalSystem ℂ m P :=
  framedOf D (systemOf r.hom τ) (fun p => twist r.hom τ • r.flag p) fun p δ hδ => by
    rw [transport_systemOf_loop, smul_smul, inv_mul_cancel_right, mul_smul, r.fixed p δ hδ]

/-- Its flags on the discs. -/
theorem flag_ofRep (r : FramedRep D m) (τ : ↥((P : Set M)ᶜ) → PGL(m, ℂ)) {p : P}
    {z : ↥((P : Set M)ᶜ)} {γ : Path (D.base p) z} (hγ : ∀ t, (γ t : M) ∈ D.disc p) :
    (ofRep r τ).flag p z =
      transport (ofRep r τ).localSystem ((D.arc p).trans γ) • twist r.hom τ • r.flag p :=
  flag_framedOf _ hγ

/-- Its framed representation is the given one, moved by an element of `PGL_m(ℂ)`. -/
theorem isRepOf_ofRep (r : FramedRep D m) (τ : ↥((P : Set M)ᶜ) → PGL(m, ℂ)) :
    IsRepOf (ofRep r τ) (twist r.hom τ • r) :=
  ⟨MonoidHom.ext fun γ => Quotient.inductionOn γ fun γ => transport_systemOf_loop r.hom τ γ,
    fun _ => Eventually.of_forall fun _ _ hγ => flag_ofRep r τ hγ⟩

/-- **Every framed representation is that of a framed local system.** -/
theorem exists_isRepOf_eq (r : FramedRep D m) : ∃ L : FramedLocalSystem ℂ m P, IsRepOf L r := by
  refine ⟨ofRep r fun _ => r.hom (FundamentalGroup.fromPath ⟦way x₀ x₀⟧), ?_⟩
  have h := isRepOf_ofRep r fun _ => r.hom (FundamentalGroup.fromPath ⟦way x₀ x₀⟧)
  rwa [twist, mul_inv_cancel, one_smul] at h

end ComparisonTheorems.FramedModuli

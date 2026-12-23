import Canon.AlgebraicTopology.Spectrum.ChangeOfUniverse.Equivariant
import Mathlib.RepresentationTheory.Invariants


universe w u u' v

open CategoryTheory OnePoint Topology

noncomputable section

namespace CoordinateFree

variable {G H G₁ G₂ : Type w} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]
  {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {U' : Type u'} [NormedAddCommGroup U'] [InnerProductSpace ℝ U'] {𝒰 : GUniverse G U}

def Prespectrum.Homotopy.IsGHomotopy {X Y : GPrespectrum.{w, u, v} 𝒰}
    {f g : X.toPrespectrum ⟶ Y.toPrespectrum} (H : Prespectrum.Homotopy f g) : Prop :=
  ∀ V k t x, H.map V (t, X.act V k x) = Y.act V k (H.map V (t, x))

def LinearIsometrySpace.boundedFiltration (V : ℕ → ℕ → Submodule ℝ U)
    (V' : ℕ → ℕ → Submodule ℝ U') (n : ℕ) : Set (LinearIsometrySpace U U') :=
  {f | ∀ k i, ∀ v ∈ V k i,
    f v ∈ ⨆ (k' : Fin (n * (k + i + 1) + 1)) (i' : Fin (n * (k + i + 1) + 1)), V' k' i'}

def LinearIsometrySpace.bounded (V : ℕ → ℕ → Submodule ℝ U) (V' : ℕ → ℕ → Submodule ℝ U') :
    Set (LinearIsometrySpace U U') :=
  ⋃ n, boundedFiltration V V' n

section FixedPoints

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type u'} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def fixedSubspace (ρ : G →* (V ≃ₗᵢ[ℝ] V)) : Submodule ℝ V :=
  Representation.invariants
    { toFun := fun g => ((ρ g).toLinearEquiv : V →ₗ[ℝ] V)
      map_one' := by rw [map_one]; rfl
      map_mul' := fun g h => by rw [map_mul]; rfl : Representation ℝ G V }

variable (V W) in
def complementBundle [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] : Set ((V →L[ℝ] W) × W) :=
  {p | (∀ v, ‖p.1 v‖ = ‖v‖) ∧ p.2 ∈ (LinearMap.range (p.1 : V →ₗ[ℝ] W))ᗮ}

def fixedComplementBundle [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (σ : G →* (W ≃ₗᵢ[ℝ] W)) : Set ((V →L[ℝ] W) × W) :=
  {p | p ∈ complementBundle V W ∧ ∀ g, (∀ v, p.1 (ρ g v) = σ g (p.1 v)) ∧ σ g p.2 = p.2}

def fixedPointsCollapse [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (σ : G →* (W ≃ₗᵢ[ℝ] W)) :
    OnePoint (fixedComplementBundle ρ σ) →
      OnePoint (complementBundle (fixedSubspace ρ) (fixedSubspace σ)) := fun z =>
  z.elim ∞ fun p =>
    have hf : ∀ v : fixedSubspace ρ, p.1.1 v ∈ fixedSubspace σ := fun v =>
      (Representation.mem_invariants _ _).2 fun g =>
        ((p.2.2 g).1 v).symm.trans (congrArg p.1.1 ((Representation.mem_invariants _ _).1 v.2 g))
    ↑(⟨((p.1.1.comp (fixedSubspace ρ).subtypeL).codRestrict _ hf,
      ⟨p.1.2, (Representation.mem_invariants _ _).2 fun g => (p.2.2 g).2⟩),
      fun v => p.2.1.1 v, fun _ ⟨v, hv⟩ => hv ▸ (p.2.1.2 _ ⟨v, rfl⟩)⟩ :
        complementBundle (fixedSubspace ρ) (fixedSubspace σ))

end FixedPoints

structure UntwistingHomotopy {π : Type w} [Group π] [TopologicalSpace π]
    (𝒰 : GUniverse (G × π) U) (𝒰' : GUniverse (G × π) U') {X : Type*} [TopologicalSpace X]
    [MulAction (G × π) X] [ContinuousSMul (G × π) X] (χ : C(X, LinearIsometrySpace U U'))
    (hχ : ∀ (p : G × π) x, χ (p • x) = 𝒰.conj 𝒰' p (χ x)) (f : LinearIsometrySpace U U') where
  homotopy : χ.Homotopy (.const X f)
  map_smul : ∀ (g : G) t x, homotopy (t, ((g, 1) : G × π) • x) = 𝒰.conj 𝒰' (g, 1) (homotopy (t, x))

structure IsometryHom {A : IndexingSet U} {A' : IndexingSet U'} (j : U →ₗᵢ[ℝ] U')
    (X : Prespectrum.{u, v} A) (Y : Prespectrum.{u', v} A') where
  map : ∀ (V : A) (W : A'), V.1.map j.toLinearMap ≤ W.1 →
    C(X.space V × OnePoint ↥(W.1 ⊓ (V.1.map j.toLinearMap)ᗮ), Y.space W)
  map_base : ∀ V W h a, map V W h (X.base V, a) = Y.base W
  map_infty : ∀ V W h x, map V W h (x, ∞) = Y.base W
  map_right : ∀ (V : A) (W W' : A') h (hW : W.1 ≤ W'.1) x (a : ↥(W.1 ⊓ (V.1.map j.toLinearMap)ᗮ))
    (b : ↥(W'.1 ⊓ W.1ᗮ)) (c : ↥(W'.1 ⊓ (V.1.map j.toLinearMap)ᗮ)), (c : U') = a + b →
    Y.structureMap W W' hW (map V W h (x, .some a), .some b) = map V W' (h.trans hW) (x, .some c)
  map_left : ∀ (V V' : A) (W : A') (hV : V.1 ≤ V'.1) h' x (c : ↥(V'.1 ⊓ V.1ᗮ))
    (a : ↥(W.1 ⊓ (V'.1.map j.toLinearMap)ᗮ)) (b : ↥(W.1 ⊓ (V.1.map j.toLinearMap)ᗮ)),
    (b : U') = j c + a → map V' W h' (X.structureMap V V' hV (x, .some c), .some a) =
      map V W ((Submodule.map_mono hV).trans h') (x, .some b)

structure ChangeOfGroupHom {𝒰₁ : GUniverse G₁ U} {𝒰₂ : GUniverse G₂ U'} (β₁ : H →* G₁)
    (β₂ : H →* G₂) (j : U →ₗᵢ[ℝ] U') (X : GPrespectrum.{w, u, v} 𝒰₁)
    (Y : GPrespectrum.{w, u', v} 𝒰₂) extends IsometryHom j X.toPrespectrum Y.toPrespectrum where
  map_act : ∀ (h : H) (V : 𝒰₁.indexingSet) (W : 𝒰₂.indexingSet) hW x
    (a b : ↥(W.1 ⊓ (V.1.map j.toLinearMap)ᗮ)),
    (b : U') = 𝒰₂.act (β₂ h) a →
      map V W hW (X.act V (β₁ h) x, .some b) = Y.act W (β₂ h) (map V W hW (x, .some a))

variable {𝒰₁ : GUniverse G₁ U} {𝒰₂ : GUniverse G₂ U'}

def ChangeOfGroupHom.postcomp {β₁ : H →* G₁} {β₂ : H →* G₂} {j : U →ₗᵢ[ℝ] U'}
    {X : GPrespectrum.{w, u, v} 𝒰₁} {Y Y' : GSpectrum.{w, u', v} 𝒰₂}
    (k : ChangeOfGroupHom β₁ β₂ j X Y.obj) (φ : Y ⟶ Y') : ChangeOfGroupHom β₁ β₂ j X Y'.obj where
  map V W h := (φ.hom.toHom.map W).comp (k.map V W h)
  map_base V W h a := by simp only [ContinuousMap.comp_apply, k.map_base, φ.hom.toHom.map_base]
  map_infty V W h x := by simp only [ContinuousMap.comp_apply, k.map_infty, φ.hom.toHom.map_base]
  map_right V W W' h hW x a b c hc :=
    (φ.hom.toHom.map_structureMap W W' hW _).symm.trans
      (congrArg (φ.hom.toHom.map W') (k.map_right V W W' h hW x a b c hc))
  map_left V V' W hV h' x c a b hb :=
    congrArg (φ.hom.toHom.map W) (k.map_left V V' W hV h' x c a b hb)
  map_act h V W hW x a b hb := by
    simp only [ContinuousMap.comp_apply, k.map_act h V W hW x a b hb, φ.hom.map_act]

def ChangeOfGroupHom.precomp {β₁ : H →* G₁} {β₂ : H →* G₂} {j : U →ₗᵢ[ℝ] U'}
    {X X' : GSpectrum.{w, u, v} 𝒰₁} {Y : GPrespectrum.{w, u', v} 𝒰₂} (φ : X' ⟶ X)
    (k : ChangeOfGroupHom β₁ β₂ j X.obj Y) : ChangeOfGroupHom β₁ β₂ j X'.obj Y where
  map V W h := (k.map V W h).comp ((φ.hom.toHom.map V).prodMap (ContinuousMap.id _))
  map_base V W h a :=
    (congrArg (fun y => k.map V W h (y, a)) (φ.hom.toHom.map_base V)).trans (k.map_base V W h a)
  map_infty V W h _ := k.map_infty V W h _
  map_right V W W' h hW _ a b c hc := k.map_right V W W' h hW _ a b c hc
  map_left V V' W hV h' x c a b hb :=
    (congrArg (fun y => k.map V' W h' (y, .some a))
      (φ.hom.toHom.map_structureMap V V' hV (x, .some c))).trans
        (k.map_left V V' W hV h' _ c a b hb)
  map_act h V W hW x a b hb :=
    (congrArg (fun y => k.map V W hW (y, .some b)) (φ.hom.map_act V (β₁ h) x)).trans
      (k.map_act h V W hW _ a b hb)

structure CoherentUniverses {ι : Type*} (Γ : ι → Type w) [∀ i, Group (Γ i)]
    [∀ i, TopologicalSpace (Γ i)] (Ū : ι → Type u) [∀ i, NormedAddCommGroup (Ū i)]
    [∀ i, InnerProductSpace ℝ (Ū i)] where
  hom : ∀ i k, Set (Γ i →* Γ k)
  id_mem : ∀ i, MonoidHom.id (Γ i) ∈ hom i i
  comp_mem : ∀ i k l (α : Γ k →* Γ l) (δ : Γ i →* Γ k), α ∈ hom k l → δ ∈ hom i k →
    α.comp δ ∈ hom i l
  continuous_hom : ∀ i k, ∀ α ∈ hom i k, Continuous α
  gUniverse : ∀ i, GUniverse (Γ i) (Ū i)
  isComplete : ∀ i, (gUniverse i).IsComplete
  iso : ∀ i k, (Γ i →* Γ k) → (Ū k →ₗᵢ[ℝ] Ū i)
  iso_act : ∀ i k, ∀ α ∈ hom i k, ∀ h u,
    iso i k α ((gUniverse k).act (α h) u) = (gUniverse i).act h (iso i k α u)
  iso_id : ∀ i, iso i i (MonoidHom.id (Γ i)) = LinearIsometry.id
  iso_comp_joined : ∀ i k l (α : Γ k →* Γ l) (δ : Γ i →* Γ k), α ∈ hom k l → δ ∈ hom i k →
    JoinedIn {f : LinearIsometrySpace (Ū l) (Ū i) |
        ∀ h u, f ((gUniverse l).act (α (δ h)) u) = (gUniverse i).act h (f u)}
      ⟨iso i l (α.comp δ)⟩ ⟨(iso i k δ).comp (iso k l α)⟩

def ChangeOfGroupHom.fixedLevelMap {β₁ : H →* G₁} {β₂ : H →* G₂} {j : U →ₗᵢ[ℝ] U'}
    {X : GPrespectrum.{w, u, v} 𝒰₁} {Y : GPrespectrum.{w, u', v} 𝒰₂}
    (ζ : ChangeOfGroupHom β₁ β₂ j X Y) (K : Subgroup H) (V : 𝒰₁.indexingSet)
    (W : 𝒰₂.indexingSet) (hW : V.1.map j.toLinearMap = W.1) :
    C({x // ∀ k ∈ K, X.act V (β₁ k) x = x}, {y // ∀ k ∈ K, Y.act W (β₂ k) y = y}) :=
  ⟨fun x => ⟨ζ.map V W hW.le (x.1, .some 0), fun k hk => by
      rw [← ζ.map_act k V W hW.le x.1 0 0 (by simp only [ZeroMemClass.coe_zero, map_zero]),
        x.2 k hk]⟩,
    ((ζ.map V W hW.le).continuous.comp
      (continuous_subtype_val.prodMk continuous_const)).subtype_mk _⟩

def ChangeOfGroupHom.IsEquivalence {β₁ : H →* G₁} {β₂ : H →* G₂} {j : U →ₗᵢ[ℝ] U'}
    {X : GPrespectrum.{w, u, v} 𝒰₁} {Y : GPrespectrum.{w, u', v} 𝒰₂}
    (ζ : ChangeOfGroupHom β₁ β₂ j X Y) : Prop :=
  ∀ (K : Subgroup H), IsClosed (K : Set H) → ∀ (V : 𝒰₁.indexingSet) (W : 𝒰₂.indexingSet)
    (hW : V.1.map j.toLinearMap = W.1) (n : ℕ) x,
    Function.Bijective <| Quotient.map' (s₁ := GenLoop.Homotopic.setoid (Fin n) x)
      (s₂ := GenLoop.Homotopic.setoid (Fin n) (ζ.fixedLevelMap K V W hW x))
      (fun p => ⟨(ζ.fixedLevelMap K V W hW).comp p.1, fun t ht =>
        congrArg (ζ.fixedLevelMap K V W hW) (p.2 t ht)⟩)
      (fun _ _ ⟨F⟩ => ⟨F.compContinuousMap _⟩)

structure FiniteGroupAction [Finite G] (𝒰 : GUniverse G U) {A : IndexingSet U}
    (E : Prespectrum.{u, v} A) where
  zeta : ∀ g, IsometryHom (𝒰.act g).toLinearIsometry E E
  zeta_one : ∀ (V W : A) h h' x (a : ↥(W.1 ⊓ (V.1.map (𝒰.act 1).toLinearIsometry.toLinearMap)ᗮ))
    (b : ↥(W.1 ⊓ V.1ᗮ)), (a : U) = b →
      (zeta 1).map V W h (x, .some a) = E.structureMap V W h' (x, .some b)
  zeta_mul : ∀ (g k : G) (V W W' : A) h h' h'' x
    (a : ↥(W.1 ⊓ (V.1.map (𝒰.act k).toLinearIsometry.toLinearMap)ᗮ))
    (b : ↥(W'.1 ⊓ (W.1.map (𝒰.act g).toLinearIsometry.toLinearMap)ᗮ))
    (c : ↥(W'.1 ⊓ (V.1.map (𝒰.act (g * k)).toLinearIsometry.toLinearMap)ᗮ)),
    (c : U) = 𝒰.act g a + b →
    (zeta g).map W W' h' ((zeta k).map V W h (x, .some a), .some b) =
      (zeta (g * k)).map V W' h'' (x, .some c)

end CoordinateFree

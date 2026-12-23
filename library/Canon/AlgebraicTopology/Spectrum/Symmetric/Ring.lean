import Canon.AlgebraicTopology.SimplicialSet.Pointed
import Canon.AlgebraicTopology.Spectrum.Symmetric.SuspensionSpectrum

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.SymmetricSpectrum

/-- A bimorphism `b : (X, Y) → Z` of symmetric spectra: based `Σp × Σq`-equivariant maps
`b_{p,q} : Xₚ ∧ Y_q → Z_{p+q}` (indexed by `k = p + q`) with
`b_{p,q+1} ∘ (X ∧ σ) = σ ∘ (b_{p,q} ∧ S¹)` and
`σ ∘ (b_{p,q} ∧ S¹) = (1 × χ_{1,q}) ∘ b_{p+1,q} ∘ (σ ∧ Y) ∘ (X ∧ twist)` (diagram (5.1)).
See more: Schwede, Symmetric spectra, §5.1(A), diagram (5.1).
Catalogue: ht-def-bimorphism-bilinear-morphism-of-spectra. -/
structure Bimorphism (X Y Z : SSet.SymmetricSpectrum.{u}) where
  b : ∀ p q k, p + q = k → (X.X p ⊗ Y.X q ⟶ Z.X k)
  base_left : ∀ p q k h, (X.base p ▷ Y.X q) ≫ b p q k h = toUnit _ ≫ Z.base k
  base_right : ∀ p q k h, (X.X p ◁ Y.base q) ≫ b p q k h = toUnit _ ≫ Z.base k
  equivariant : ∀ p q k (h : p + q = k) γ τ, ((X.act p γ).hom ⊗ₘ (Y.act q τ).hom) ≫ b p q k h =
    b p q k h ≫ (Z.act k ((finCongr h).permCongr (Equiv.Perm.blockSum p q (γ, τ)))).hom
  σ_right : ∀ p q, (X.X p ◁ Y.σ q) ≫ b p (q + 1) (p + q + 1) rfl =
    (α_ _ _ _).inv ≫ (b p q (p + q) rfl ▷ Δ[1]) ≫ Z.σ (p + q)
  σ_left : ∀ p q, (b p q (p + q) rfl ▷ Δ[1]) ≫ Z.σ (p + q) =
    (α_ _ _ _).hom ≫ (X.X p ◁ lift (snd _ _) (fst _ _)) ≫ (α_ _ _ _).inv ≫ (X.σ p ▷ Y.X q) ≫
      b (p + 1) q (p + q + 1) (Nat.add_right_comm p 1 q) ≫ (Z.act (p + q + 1)
        (Equiv.Perm.blockSum p (q + 1)
          (1, Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q)))).hom

/-- A symmetric ring spectrum: a monoid in `(Sp^Σ, ∧, S)`, given as a symmetric spectrum `R` with a
multiplication bimorphism `μ : (R, R) → R` and a unit map `ι : S → R`, with
`μ(μ(x, y), z) = μ(x, μ(y, z))`, `μ_{p,q}(x, ι s) = σ^q(x, s)` and
`μ_{q,p}(ι s, x) = χ_{p,q} σ^q(x, s)` for `s` a non-base simplex of `S^q`.
See more: Hovey–Shipley–Smith, Symmetric spectra, §5.3, unnumbered (opening paragraph).
See more: Schwede, Symmetric spectra, Construction 5.24.
Catalogue: ht-def-symmetric-ring-spectrum. -/
structure SmashMonoid where
  X : SSet.SymmetricSpectrum.{u}
  mul : Bimorphism X X X
  one : Hom sphereSpectrum.{u} X
  mul_assoc : ∀ p q r, (mul.b p q (p + q) rfl ▷ X.X r) ≫ mul.b (p + q) r (p + q + r) rfl =
    (α_ _ _ _).hom ≫ (X.X p ◁ mul.b q r (q + r) rfl) ≫
      mul.b p (q + r) (p + q + r) (Nat.add_assoc p q r).symm
  mul_one : ∀ p q k (x : (X.X p).obj k) (v : OpenCube.{u} q k),
    (mul.b p q (p + q) rfl).app k ⟨x, (one.app q).app k (some v)⟩ = iterStructureMap X.σ p k q x v.1
  one_mul : ∀ p q k (x : (X.X p).obj k) (v : OpenCube.{u} q k),
    (mul.b q p (p + q) (Nat.add_comm q p)).app k ⟨(one.app q).app k (some v), x⟩ =
      (X.act (p + q) (Equiv.Perm.blockShuffle p q)).hom.app k (iterStructureMap X.σ p k q x v.1)

/-- A commutative symmetric ring spectrum: a commutative monoid in `(Sp^Σ, ∧, S)`, a smash monoid
whose multiplication commutes with the twist, `μ_{q,p}(y, x) = χ_{p,q} μ_{p,q}(x, y)`.
See more: Hovey–Shipley–Smith, Symmetric spectra, §5.3, unnumbered (opening paragraph).
See more: Schwede, Symmetric spectra, p. 10, unnumbered (after the symmetric ring spectrum axioms).
Catalogue: ht-def-commutative-symmetric-ring-spectrum. -/
structure CommSmashMonoid extends SmashMonoid.{u} where
  mul_comm : ∀ p q, lift (snd _ _) (fst _ _) ≫ mul.b q p (p + q) (Nat.add_comm q p) =
    mul.b p q (p + q) rfl ≫ (X.act (p + q) (Equiv.Perm.blockShuffle p q)).hom

end SSet.SymmetricSpectrum

/-- The `p`-fold smash power `Sᵖ = (S¹)^∧p` of the simplicial circle, modelled as `Δ[1]ᵖ/∂`
(`S⁰` is two points), a pointed `Σₚ`-simplicial set: `Σₚ` permutes the smash factors on the left,
`γ · (t₁, …, tₚ) = (t_{γ⁻¹(1)}, …, t_{γ⁻¹(p)})`, fixing the basepoint.
See more: Hovey–Shipley–Smith, Symmetric spectra, §1.2, unnumbered.
Catalogue: ht-def-p-fold-smash-power-of-the-simplicial-circle-with-permutation. -/
noncomputable def PointedSSet.circleSmashPow (p : ℕ) :
    Under (𝟙_ (Action SSet.{u} (Equiv.Perm (Fin p)))) :=
  Under.mk (Y := ⟨SSet.sphereLevel.{u} p, (Aut.toEnd _).comp (SSet.sphereLevelAction.{u} p)⟩)
    ⟨SSet.SymmetricSpectrum.sphereSpectrum.{u}.base p, fun γ =>
      show 𝟙 _ ≫ _ = _ ≫ (SSet.sphereLevelAction.{u} p γ).hom from
        (Category.id_comp _).trans (SSet.SymmetricSpectrum.sphereSpectrum.{u}.act_base p γ).symm⟩

variable (A : Type u) [AddCommGroup A]

/-- The map `A[K] → A[L]`, `Σ aᵢ xᵢ ↦ Σ aᵢ f(xᵢ)`, of a based map of sets.
See more: Schwede, Symmetric spectra, Example 1.14.
Catalogue: ht-con-eilenberg-maclane-spectrum-5. -/
noncomputable def ReducedLinearization.mapOf {K L : Type u} {k₀ : K} {l₀ : L} (f : K → L)
    (hf : f k₀ = l₀) : ReducedLinearization A K k₀ →+ ReducedLinearization A L l₀ :=
  QuotientAddGroup.map _ _ (Finsupp.mapDomain.addMonoidHom f) (by
    rintro _ ⟨a, rfl⟩
    exact ⟨a, by rw [Finsupp.singleAddHom_apply, Finsupp.mapDomain.addMonoidHom_apply,
      Finsupp.singleAddHom_apply, Finsupp.mapDomain_single, hf]⟩)

/-- The levelwise reduced linearization `A[L]` of a simplicial set `L` based at `ℓ`, with
`A[L]ₖ` the `A`-combinations of `k`-simplices modulo the basepoint.
See more: Schwede, Symmetric spectra, Example 1.14.
Catalogue: ht-con-eilenberg-maclane-spectrum-5. -/
noncomputable def SSet.reducedLinearization (L : SSet.{u}) (ℓ : 𝟙_ SSet.{u} ⟶ L) : SSet.{u} where
  obj k := ReducedLinearization A (L.obj k) (ℓ.app k PUnit.unit)
  map {k k'} θ := TypeCat.ofHom (ReducedLinearization.mapOf A (fun x => L.map θ x)
    (show L.map θ (ℓ.app k PUnit.unit) = ℓ.app k' PUnit.unit from
      (NatTrans.naturality_apply ℓ θ PUnit.unit).symm))
  map_id k := ConcreteCategory.hom_ext _ _ fun y => by
    obtain ⟨F, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact congrArg QuotientAddGroup.mk ((congrArg (fun g : L.obj k ⟶ L.obj k =>
      Finsupp.mapDomain (fun x => g x) F) (L.map_id k)).trans Finsupp.mapDomain_id)
  map_comp {k k' k''} θ θ' := ConcreteCategory.hom_ext _ _ fun y => by
    obtain ⟨F, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact congrArg QuotientAddGroup.mk ((congrArg (fun g : L.obj k ⟶ L.obj k'' =>
      Finsupp.mapDomain (fun x => g x) F) (L.map_comp θ θ')).trans
        (Finsupp.mapDomain_comp (f := fun x => L.map θ x) (g := fun x => L.map θ' x)))

/-- The reduced linearization `K ↦ A[K]` as a functor on pointed simplicial sets.
See more: Schwede, Symmetric spectra, Example 1.14.
Catalogue: ht-con-eilenberg-maclane-spectrum-5. -/
noncomputable def PointedSSet.reducedLinearization (A : Type u) [AddCommGroup A] :
    PointedSSet.{u} ⥤ SSet.{u} where
  obj K := SSet.reducedLinearization A K.right (K.hom : 𝟙_ SSet.{u} ⟶ K.right)
  map {K L} f :=
    { app k := TypeCat.ofHom (ReducedLinearization.mapOf A (fun x => f.right.app k x)
        (show f.right.app k (K.hom.app k PUnit.unit) = L.hom.app k PUnit.unit from
          ConcreteCategory.congr_hom (NatTrans.congr_app (Under.w f :
            (K.hom : 𝟙_ SSet.{u} ⟶ K.right) ≫ f.right = L.hom) k) PUnit.unit))
      naturality k k' θ := ConcreteCategory.hom_ext _ _ fun y => by
        obtain ⟨F, rfl⟩ := QuotientAddGroup.mk_surjective y
        exact congrArg QuotientAddGroup.mk ((Finsupp.mapDomain_comp
          (f := fun x => K.right.map θ x) (g := fun x => f.right.app k' x)).symm.trans
          ((congrArg (Finsupp.mapDomain · F) (funext fun x =>
            NatTrans.naturality_apply f.right θ x)).trans (Finsupp.mapDomain_comp
              (f := fun x => f.right.app k x) (g := fun x => L.right.map θ x)))) }
  map_id K := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun y => by
    obtain ⟨F, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact congrArg QuotientAddGroup.mk Finsupp.mapDomain_id)
  map_comp {K L M} f g := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun y => by
    obtain ⟨F, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact congrArg QuotientAddGroup.mk
      (Finsupp.mapDomain_comp (f := fun x => f.right.app k x) (g := fun x => g.right.app k x)))

namespace SSet.SymmetricSpectrum

/-- The structure map `A[Xₙ] ∧ S¹ → A[Xₙ₊₁]`, `(Σ aᵢ xᵢ, t) ↦ Σ aᵢ σ(xᵢ, t)`.
See more: Schwede, Symmetric spectra, Definition 6.24.
Catalogue: ht-def-a-linearization-of-a-symmetric-spectrum-of-simplicial-sets. -/
noncomputable def linearizationσ (X : SSet.SymmetricSpectrum.{u}) (n : ℕ) :
    SSet.reducedLinearization A (X.X n) (X.base n) ⊗ Δ[1] ⟶
      SSet.reducedLinearization A (X.X (n + 1)) (X.base (n + 1)) where
  app k := TypeCat.ofHom fun yt => ReducedLinearization.mapOf A (fun x => (X.σ n).app k ⟨x, yt.2⟩)
    (show (X.σ n).app k ⟨(X.base n).app k PUnit.unit, yt.2⟩ = (X.base (n + 1)).app k PUnit.unit
      from ConcreteCategory.congr_hom (NatTrans.congr_app (X.σ_base n) k) ⟨PUnit.unit, yt.2⟩) yt.1
  naturality k k' θ := ConcreteCategory.hom_ext _ _ fun ⟨y, t⟩ => by
    obtain ⟨F, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact congrArg QuotientAddGroup.mk ((Finsupp.mapDomain_comp (f := fun x => (X.X n).map θ x)
      (g := fun x => (X.σ n).app k' ⟨x, (Δ[1] : SSet.{u}).map θ t⟩)).symm.trans
      ((congrArg (Finsupp.mapDomain · F) (funext fun x =>
        NatTrans.naturality_apply (X.σ n) θ ⟨x, t⟩)).trans
        (Finsupp.mapDomain_comp (f := fun x => (X.σ n).app k ⟨x, t⟩)
          (g := fun x => (X.X (n + 1)).map θ x))))

/-- The levelwise reduced `A`-linearization `A[X]` of a symmetric spectrum, based at `0`.
See more: Schwede, Symmetric spectra, Definition 6.24.
Catalogue: ht-def-a-linearization-of-a-symmetric-spectrum-of-simplicial-sets. -/
noncomputable def linearization (A : Type u) [AddCommGroup A] (X : SSet.SymmetricSpectrum.{u}) :
    SSet.SymmetricSpectrum.{u} where
  X n := SSet.reducedLinearization A (X.X n) (X.base n)
  base n := { app k := TypeCat.ofHom fun _ =>
                (0 : ReducedLinearization A ((X.X n).obj k) ((X.base n).app k PUnit.unit))
              naturality k k' θ := ConcreteCategory.hom_ext _ _ fun _ =>
                (map_zero (ReducedLinearization.mapOf A (fun x => (X.X n).map θ x)
                  (show (X.X n).map θ ((X.base n).app k PUnit.unit) = (X.base n).app k' PUnit.unit
                    from (NatTrans.naturality_apply (X.base n) θ PUnit.unit).symm))).symm }
  act n := ((PointedSSet.reducedLinearization A).mapAut (Under.mk (X.base n))).comp
    { toFun γ := Under.isoMk (X.act n γ) (X.act_base n γ)
      map_one' := Iso.ext (Under.UnderMorphism.ext (congrArg Iso.hom (map_one (X.act n))))
      map_mul' γ δ := Iso.ext (Under.UnderMorphism.ext (congrArg Iso.hom (map_mul (X.act n) γ δ))) }
  act_base n γ := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun _ =>
    map_zero (ReducedLinearization.mapOf A (fun x => (X.act n γ).hom.app k x)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (X.act_base n γ) k) PUnit.unit)))
  σ := linearizationσ A X
  σ_base n := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨_, t⟩ =>
    map_zero (ReducedLinearization.mapOf A (fun x => (X.σ n).app k ⟨x, t⟩)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (X.σ_base n) k) ⟨PUnit.unit, t⟩)))
  σ_boundary n := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨y, t⟩ => by
    obtain ⟨F, rfl⟩ := QuotientAddGroup.mk_surjective y
    have hc (x : (X.X n).obj k) : (X.σ n).app k ⟨x, t.1⟩ = (X.base (n + 1)).app k PUnit.unit :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (X.σ_boundary n) k) ⟨x, t⟩
    show (QuotientAddGroup.mk (Finsupp.mapDomain (fun x => (X.σ n).app k ⟨x, t.1⟩) F) :
      ReducedLinearization A ((X.X (n + 1)).obj k) ((X.base (n + 1)).app k PUnit.unit)) = 0
    refine (QuotientAddGroup.eq_zero_iff _).2 ?_
    exact F.induction_linear ((congrArg (· ∈ _) Finsupp.mapDomain_zero).mpr (zero_mem _))
      (fun F G hF hG => (congrArg (· ∈ _) Finsupp.mapDomain_add).mpr (add_mem hF hG))
      fun x a => ⟨a, (Finsupp.singleAddHom_apply _ _).trans ((Finsupp.mapDomain_single
        (f := fun x => (X.σ n).app k ⟨x, t.1⟩) (a := x) (b := a)).trans
          (congrArg (Finsupp.single · a) (hc x))).symm⟩)
  equivariant n m γ τ k y v := by
    have hb (m : ℕ) (v : Fin m → (Δ[1] : SSet.{u}).obj k) : iterStructureMap X.σ n k m
        ((X.base n).app k PUnit.unit) v = (X.base (n + m)).app k PUnit.unit := by
      induction m with
      | zero => rfl
      | succ m ih => exact (congrArg (fun x => (X.σ (n + m)).app k ⟨x, v (Fin.last m)⟩)
          (ih (Fin.init v))).trans (ConcreteCategory.congr_hom
            (NatTrans.congr_app (X.σ_base (n + m)) k) ⟨PUnit.unit, v (Fin.last m)⟩)
    have it (m : ℕ) (y) (v : Fin m → (Δ[1] : SSet.{u}).obj k) :
        iterStructureMap (linearizationσ A X) n k m y v = ReducedLinearization.mapOf A
          (fun x => iterStructureMap X.σ n k m x v) (hb m v) y := by
      induction m with
      | zero =>
        obtain ⟨F, rfl⟩ := QuotientAddGroup.mk_surjective y
        exact congrArg QuotientAddGroup.mk (Finsupp.mapDomain_id (v := F)).symm
      | succ m ih =>
        rw [iterStructureMap, ih]
        obtain ⟨F, rfl⟩ := QuotientAddGroup.mk_surjective y
        exact congrArg QuotientAddGroup.mk
          (Finsupp.mapDomain_comp (f := fun x => iterStructureMap X.σ n k m x (Fin.init v))
            (g := fun x => (X.σ (n + m)).app k ⟨x, v (Fin.last m)⟩)).symm
    rw [it, it]
    obtain ⟨F, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact congrArg QuotientAddGroup.mk ((Finsupp.mapDomain_comp
      (f := fun x => (X.act n γ).hom.app k x)
      (g := fun x => iterStructureMap X.σ n k m x fun i => v (τ.symm i))).symm.trans
      ((congrArg (Finsupp.mapDomain · F) (funext fun x => X.equivariant n m γ τ k x v)).trans
        (Finsupp.mapDomain_comp (f := fun x => iterStructureMap X.σ n k m x v)
          (g := fun x => (X.act (n + m) (Equiv.Perm.blockSum n m (γ, τ))).hom.app k x))))

/-- The Eilenberg–MacLane symmetric spectrum `HA` of an abelian group `A`: level `n` is
`A ⊗ Sⁿ = A[Sⁿ]`, whose `k`-simplices are the `A`-combinations of the non-base `k`-simplices of
`Sⁿ` (the basepoint is `0`), with `Σₙ` permuting generators and `σ(Σ aᵢ vᵢ, t) = Σ aᵢ (vᵢ, t)`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Example 1.2.5.
See more: Schwede, Symmetric spectra, Example 1.14.
Catalogue: ht-con-eilenberg-maclane-spectrum-5. -/
noncomputable def eilenbergMacLane (A : Type u) [AddCommGroup A] : SSet.SymmetricSpectrum.{u} :=
  linearization A sphereSpectrum.{u}

end SSet.SymmetricSpectrum

import Canon.AlgebraicTopology.Spectrum.Symmetric.CofiberSequence
import Canon.AlgebraicTopology.Spectrum.Symmetric.NaiveSpectrum
import Canon.AlgebraicTopology.Spectrum.Symmetric.Sequence


namespace CofiberSpectra

open CategoryTheory Limits unitInterval OnePoint

universe u

noncomputable def levelClass (X : TopSpectrum.{u}) (k : ℤ) {d e : ℕ} (hd : (d : ℤ) = k + e)
    (he : (-k).toNat + 2 ≤ e) (x : HomotopyGroup (Fin d) (X.X e) (X.base e)) :
    X.homotopyGroup k :=
  colimit.ι (X.homotopyLevels k) (e - ((-k).toNat + 2)) (Additive.ofMul (cast (by
    obtain ⟨j, rfl⟩ : ∃ j, e = (-k).toNat + 2 + j := ⟨e - ((-k).toNat + 2), by omega⟩
    obtain rfl : d = k.toNat + j + 2 := by omega
    rw [Nat.add_sub_cancel_left, show (-k).toNat + 2 + j = (-k).toNat + j + 2 by omega]
    try rfl) x))

def transport {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] (h : C(A, B)) {a : A}
    {b : B} (hab : h a = b) (d : ℕ) : HomotopyGroup (Fin d) A a → HomotopyGroup (Fin d) B b :=
  fun x => hab ▸ Quotient.map' (s₁ := GenLoop.Homotopic.setoid _ a)
    (s₂ := GenLoop.Homotopic.setoid _ (h a))
    (fun p => ⟨h.comp p.1, fun t ht => congrArg h (p.2 t ht)⟩)
    (fun _ _ ⟨H⟩ => ⟨H.compContinuousMap h⟩) x

abbrev SuspCarrier {A : Type u} [TopologicalSpace A] (a₀ : A) : Type u :=
  Quot fun p q : A × I => PointedTopCat.SuspensionCollapsed a₀ p ∧
    PointedTopCat.SuspensionCollapsed a₀ q

structure SuspSpectrum (X : TopSpectrum.{u}) where
  spectrum : TopSpectrum.{u}
  level (n : ℕ) : SuspCarrier (X.base n) ≃ₜ spectrum.X n
  level_base (n : ℕ) : level n (Quot.mk _ (X.base n, 0)) = spectrum.base n
  level_σ (n : ℕ) (t : sphere 1) (x : X.X n) (s : I) :
    spectrum.σ n t (level n (Quot.mk _ (x, s))) = level (n + 1) (Quot.mk _ (X.σ n t x, s))

structure LoopSpectrum (X : TopSpectrum.{u}) where
  spectrum : TopSpectrum.{u}
  level (n : ℕ) : spectrum.X n ≃ Path (X.base n) (X.base n)
  continuous_level (n : ℕ) : Continuous (level n)
  kcont_level_symm (n : ℕ) : Topology.KContinuous.{u} (level n).symm
  level_base (n : ℕ) : level n (spectrum.base n) = Path.refl (X.base n)
  level_σ (n : ℕ) (t : sphere 1) (ω : spectrum.X n) (s : I) :
    level (n + 1) (spectrum.σ n t ω) s = X.σ n t (level n ω s)

structure NaiveSuspMap {X : TopSpectrum.{u}} (S : SuspSpectrum X) (k : ℤ) where
  hom : X.homotopyGroup k ⟶ S.spectrum.homotopyGroup (1 + k)
  hom_levelClass (d e : ℕ) (hd : (d : ℤ) = k + e) (he : (-k).toNat + 2 ≤ e)
    (hd' : ((d + 1 : ℕ) : ℤ) = 1 + k + e) (he' : (-(1 + k)).toNat + 2 ≤ e)
    (x : HomotopyGroup (Fin d) (X.X e) (X.base e)) :
    hom (levelClass X k hd he x) = levelClass S.spectrum (1 + k) hd' he'
      (transport ⟨S.level e, (S.level e).continuous⟩ (S.level_base e) (d + 1)
        (HomotopyGroup.suspMap x))

structure NaiveLoopMap {X : TopSpectrum.{u}} (L : LoopSpectrum X) (k : ℤ) where
  iso : L.spectrum.homotopyGroup k ≅ X.homotopyGroup (1 + k)
  iso_hom_levelClass (d e : ℕ) (hd : (d : ℤ) = k + e) (he : (-k).toNat + 2 ≤ e)
    (hd' : ((d + 1 : ℕ) : ℤ) = 1 + k + e) (he' : (-(1 + k)).toNat + 2 ≤ e)
    (x : HomotopyGroup (Fin d) (L.spectrum.X e) (L.spectrum.base e)) :
    iso.hom (levelClass L.spectrum k hd he x) = levelClass X (1 + k) hd' he'
      (HomotopyGroup.loopMap (transport ⟨L.level e, L.continuous_level e⟩ (L.level_base e) d x))

structure SmashCurryLaw (X K Z : PointedSSet.{u}) where
  equiv : (PointedSSet.smash.obj (X, K) ⟶ Z) ≃ (X ⟶ PointedSSet.mappingSpace K Z)
  equiv_apply (f : PointedSSet.smash.obj (X, K) ⟶ Z) (n m : SimplexCategory)
    (x : X.right.obj (.op n)) (k : K.right.obj (.op m)) (θ : m ⟶ n) :
    ((equiv f).right.app (.op n) x).1.app (.op m) (k, SSet.stdSimplex.objEquiv.symm θ) =
      (pushout.inl _ _ ≫ f.right).app (.op m) (X.right.map θ.op x, k)

end CofiberSpectra

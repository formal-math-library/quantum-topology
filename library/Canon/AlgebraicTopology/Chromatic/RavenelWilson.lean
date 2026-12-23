import Canon.RingTheory.HopfAlgebra.Dieudonne.Torsion
import Canon.AlgebraicTopology.Chromatic.KnLocal
import Canon.AlgebraicTopology.EilenbergMacLane.KG1
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Topology.Algebra.Module.Multilinear.Basic

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory IsLocalRing CommCocommBialgCat
open scoped TensorProduct

/-- `DM_+`: a functor from `p`-nilpotent Hopf algebras to left `D_κ`-modules which on a connected
`H` is `DM(H)` (with its `F`, `V`, `W(κ)`-action and functoriality), and off the connected objects
sends `κ[ℤ/pᵗ]` to `W(κ)/pᵗ` by chosen isomorphisms under which `ℤ/pᵗ ↪ ℤ/pᵗ⁺¹` (`1 ↦ p`) goes to
multiplication by `p`, sends `H ⊗ H'` to `DM_+(H) ⊕ DM_+(H')`, and preserves the union
`H = ⋃ₜ H[pᵗ]` (injective maps go to injective maps, and `DM_+(H)` is the union of the images of
its `pᵗ`-torsion Hopf subalgebras).
These laws determine `DM_+` when `κ` is algebraically closed. For a general perfect `κ` the
source's treatment involves the group algebras `κ[A]` and passes to `κ̄`, defining `DM_+` by
Galois descent (Hopkins–Lurie, Remark 1.4.13, Proposition 1.4.14).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 2.4.1.
Catalogue: ht-con-dieudonn-module-2. -/
structure DieudonneRing.ExtendedDieudonne (p : ℕ) [Fact p.Prime] (κ : Type w) [Field κ] [CharP κ p]
    [PerfectRing κ p] where
  functor : PNilpotentHopfCat κ p ⥤ ModuleCat.{w} (DieudonneRing p κ)
  /-- `DM_+(H) = DM(H)` for connected `H`. -/
  connectedEquiv (H : PNilpotentHopfCat κ p) (hH : Bialgebra.IsConnected κ H.obj.obj.obj) :
    functor.obj H ≃+ HopfAlgebra.DieudonneModule p κ H.obj.obj.obj
  connectedEquiv_map {H H' : PNilpotentHopfCat κ p} (hH hH') (f : H ⟶ H') (x : functor.obj H) :
    connectedEquiv H' hH' ((functor.map f).hom x) =
      HopfAlgebra.DieudonneModule.map p κ _ f.hom.hom.hom.hom (connectedEquiv H hH x)
  connectedEquiv_F (H hH) (x : functor.obj H) : connectedEquiv H hH (DieudonneRing.F p κ • x) =
    HopfAlgebra.DieudonneModule.frobenius p κ _ (connectedEquiv H hH x)
  connectedEquiv_V (H hH) (x : functor.obj H) : connectedEquiv H hH (DieudonneRing.V p κ • x) =
    HopfAlgebra.DieudonneModule.verschiebung p κ _ (connectedEquiv H hH x)
  connectedEquiv_ι (H hH) (c : WittVector p κ) (x : functor.obj H) :
    connectedEquiv H hH (DieudonneRing.ι c • x) = c • connectedEquiv H hH x
  /-- `DM_+(κ[ℤ/pᵗ]) ≅ W(κ)/pᵗ`, an isomorphism chosen for each identification of `H` with
  `κ[ℤ/pᵗ]`. -/
  groupAlgebra (H : PNilpotentHopfCat κ p) (t : ℕ) :
    (H.obj.obj.obj ≃ₐc[κ] MonoidAlgebra κ (Multiplicative (ZMod (p ^ t)))) →
      (functor.obj H ≅ (DieudonneRing.unitModP p κ t).obj)
  /-- The inclusion `ℤ/pᵗ ↪ ℤ/pᵗ⁺¹`, `1 ↦ p`, goes to multiplication by `p`,
  `W(κ)/pᵗ → W(κ)/pᵗ⁺¹`, under the chosen isomorphisms (on the generator `1`). -/
  groupAlgebra_map {H H' : PNilpotentHopfCat κ p} (t : ℕ)
    (e : H.obj.obj.obj ≃ₐc[κ] MonoidAlgebra κ (Multiplicative (ZMod (p ^ t))))
    (e' : H'.obj.obj.obj ≃ₐc[κ] MonoidAlgebra κ (Multiplicative (ZMod (p ^ (t + 1)))))
    (f : H ⟶ H') (hf : e' (f.hom.hom.hom.hom (e.symm (MonoidAlgebra.single (Multiplicative.ofAdd 1)
      1))) = MonoidAlgebra.single (Multiplicative.ofAdd (p : ZMod (p ^ (t + 1)))) 1) :
    (groupAlgebra H' (t + 1) e').hom.hom ((functor.map f).hom ((groupAlgebra H t e).inv.hom
      (Submodule.Quotient.mk (DieudonneRing.unitOne p κ)))) =
      (p : DieudonneRing p κ) • Submodule.Quotient.mk (DieudonneRing.unitOne p κ)
  /-- `DM_+(H ⊗ H') = DM_+(H) ⊕ DM_+(H')` through the maps of the inclusions `x ↦ x ⊗ 1` and
  `y ↦ 1 ⊗ y`. -/
  tensor_bijective {H H' K : PNilpotentHopfCat κ p}
    (e : K.obj.obj.obj ≃ₐc[κ] H.obj.obj.obj ⊗[κ] H'.obj.obj.obj) (f : H ⟶ K) (g : H' ⟶ K)
    (hf : ∀ x, e (f.hom.hom.hom.hom x) = x ⊗ₜ 1) (hg : ∀ y, e (g.hom.hom.hom.hom y) = 1 ⊗ₜ y) :
    Function.Bijective fun xy : functor.obj H × functor.obj H' =>
      (functor.map f).hom xy.1 + (functor.map g).hom xy.2
  /-- `DM_+` carries injective Hopf maps (the inclusions `H[pᵗ] ⊆ H[pᵗ⁺¹] ⊆ H`) to injective
  maps. -/
  map_injective {H H' : PNilpotentHopfCat κ p} (f : H ⟶ H')
    (hf : Function.Injective f.hom.hom.hom.hom) : Function.Injective (functor.map f).hom
  /-- `DM_+(⋃ₜ H[pᵗ]) = ⋃ₜ DM_+(H[pᵗ])`: every element of `DM_+(H)` comes from a `pᵗ`-torsion Hopf
  subalgebra of `H`. -/
  exists_torsion_preimage (H : PNilpotentHopfCat κ p) (x : functor.obj H) :
    ∃ (t : ℕ) (K : PNilpotentHopfCat κ p) (f : K ⟶ H),
      Bialgebra.IsTorsionBy κ K.obj.obj.obj (p ^ t) ∧ Function.Injective f.hom.hom.hom.hom ∧
        x ∈ Set.range (functor.map f).hom

section Homology

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ] [MonoidalCategory C]
  {D : Type*} [Category* D] [MonoidalCategory D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {P : Operad.EInfinityPair.{u}} {U : D ⥤ C} [U.LaxMonoidal]
 {B : Type*} [Category* B]
  [MonoidalCategory B] {suspPlus : TopCat.{w} ⥤ C}

variable {p : ℕ} {κ : Type w} [Field κ]

variable [Fact p.Prime] [CharP κ p] [PerfectRing κ p]
  (𝓓 : DieudonneRing.ExtendedDieudonne p κ)

namespace MoravaHopfHomology

/-- The `m`-dimensional loop `(s₁, …, sₘ) ↦ φ(γ₁(s₁), …, γₘ(sₘ))` of a continuous multilinear map `φ`
and loops `γᵢ` at `0`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 2.4.6.
Catalogue: ht-con-the-cup-product-multilinear-map-t-m-on-m-p-tm-arising-from-k. -/
def loopProduct {X Y : Type*} [TopologicalSpace X] [AddCommGroup X] [TopologicalSpace Y]
    [AddCommGroup Y] {m : ℕ} (φ : ContinuousMultilinearMap ℤ (fun _ : Fin m => X) Y)
    (γ : Fin m → GenLoop (Fin 1) X 0) : GenLoop (Fin m) Y 0 :=
  ⟨⟨fun s => φ fun i => γ i fun _ => s i, φ.cont.comp (by fun_prop)⟩, fun s ⟨i, hi⟩ =>
    φ.map_coord_zero i ((γ i).2 _ ⟨0, hi⟩)⟩

end MoravaHopfHomology

/-- `M = lim_t DM(H[pᵗ])`, with `DM(H[pᵗ]) = DM(H)[pᵗ]` and the tower maps induced by `[p]`: the
sequences `(x_t)` in `DM(H)` with `pᵗ x_t = 0` and `p x_{t+1} = x_t`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 2.4.3.
Catalogue: ht-not-the-dieudonn-module-m-inverse-limit-of-dm-h-p-t. -/
def HopfAlgebra.DieudonneModule.tateModule (H : Type w) [CommRing H] [Bialgebra κ H] :
    Submodule (WittVector p κ) (ℕ → HopfAlgebra.DieudonneModule p κ H) where
  carrier := {x | ∀ t, (p : WittVector p κ) ^ t • x t = 0 ∧ (p : WittVector p κ) • x (t + 1) = x t}
  add_mem' ha hb t := ⟨by rw [Pi.add_apply, smul_add, (ha t).1, (hb t).1, add_zero],
    by rw [Pi.add_apply, Pi.add_apply, smul_add, (ha t).2, (hb t).2]⟩
  zero_mem' _ := ⟨smul_zero _, smul_zero _⟩
  smul_mem' c x hx t := ⟨by rw [Pi.smul_apply, smul_comm, (hx t).1, smul_zero],
    by rw [Pi.smul_apply, Pi.smul_apply, smul_comm, (hx t).2]⟩

/-- The Frobenius `F` of `M = lim_t DM(H)[pᵗ]`, componentwise: `(x_t) ↦ (F x_t)` (`F` is additive,
so it preserves `pᵗ x_t = 0` and `p x_{t+1} = x_t`).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 2.4.3.
Catalogue: ht-not-the-dieudonn-module-m-inverse-limit-of-dm-h-p-t. -/
def HopfAlgebra.DieudonneModule.tateFrobenius (H : Type w) [CommRing H] [Bialgebra κ H] :
    HopfAlgebra.DieudonneModule.tateModule (p := p) (κ := κ) H →+
      HopfAlgebra.DieudonneModule.tateModule (p := p) (κ := κ) H where
  toFun x := ⟨fun t => HopfAlgebra.DieudonneModule.frobenius p κ H (x.1 t), fun t => by
    have h : ∀ t, (p : WittVector p κ) ^ t • x.1 t = 0 ∧
      (p : WittVector p κ) • x.1 (t + 1) = x.1 t := x.2
    refine ⟨?_, ?_⟩
    · rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ← map_nsmul,
        ← Nat.cast_smul_eq_nsmul (WittVector p κ), Nat.cast_pow, (h t).1, map_zero]
    · rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, ← Nat.cast_smul_eq_nsmul (WittVector p κ),
        (h t).2]⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)

/-- The Verschiebung `V` of `M = lim_t DM(H)[pᵗ]`, componentwise: `(x_t) ↦ (V x_t)` (`V` is
additive, so it preserves `pᵗ x_t = 0` and `p x_{t+1} = x_t`).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 2.4.3.
Catalogue: ht-not-the-dieudonn-module-m-inverse-limit-of-dm-h-p-t. -/
def HopfAlgebra.DieudonneModule.tateVerschiebung (H : Type w) [CommRing H] [Bialgebra κ H] :
    HopfAlgebra.DieudonneModule.tateModule (p := p) (κ := κ) H →+
      HopfAlgebra.DieudonneModule.tateModule (p := p) (κ := κ) H where
  toFun x := ⟨fun t => HopfAlgebra.DieudonneModule.verschiebung p κ H (x.1 t), fun t => by
    have h : ∀ t, (p : WittVector p κ) ^ t • x.1 t = 0 ∧
      (p : WittVector p κ) • x.1 (t + 1) = x.1 t := x.2
    refine ⟨?_, ?_⟩
    · rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ← map_nsmul,
        ← Nat.cast_smul_eq_nsmul (WittVector p κ), Nat.cast_pow, (h t).1, map_zero]
    · rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, ← Nat.cast_smul_eq_nsmul (WittVector p κ),
        (h t).2]⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)

end Homology

namespace DieudonneRing

variable (p : ℕ) [Fact p.Prime] (κ : Type w) [Field κ] [CharP κ p] [PerfectRing κ p] (M : Type*)
  [AddCommGroup M] [Module (WittVector p κ) M] [Module (DieudonneRing p κ) M]

/-- The Verschiebung `V(y₁ ∧ ⋯ ∧ y_d) = Vy₁ ∧ ⋯ ∧ Vy_d` of `⋀ᵈ M`, `φ⁻¹`-semilinear, for a
`D_κ`-module `M` whose `W(κ)`-action is that of `D_κ`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, p. 55-56, prose
(in the proof of Proposition 2.4.12).
Catalogue: ht-con-the-verschiebung-map-v-on-the-exterior-power-m-m. -/
structure ExteriorVerschiebung (d : ℕ) where
  compat (c : WittVector p κ) (y : M) : ι c • y = c • y
  toAddMonoidHom : ⋀[WittVector p κ]^d M →+ ⋀[WittVector p κ]^d M
  map_smul (c : WittVector p κ) (z) :
    toAddMonoidHom (c • z) = (WittVector.frobeniusEquiv p κ).symm c • toAddMonoidHom z
  map_ιMulti (y : Fin d → M) : toAddMonoidHom (exteriorPower.ιMulti _ d y) =
    exteriorPower.ιMulti _ d fun i => V p κ • y i

/-- The `D_κ`-module structure on `⋀ᵈ M`: `V` as above and the `φ`-semilinear
`F(y₁ ∧ ⋯ ∧ y_d) = p^{1-d} Fy₁ ∧ ⋯ ∧ Fy_d`, with `FV = VF = p`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, p. 81-82, prose
(in the proof of Theorem 3.3.1).
Catalogue: ht-con-dieudonn-module-structure-on-the-exterior-power-of-the-dieud. -/
structure ExteriorDieudonne (d : ℕ) extends ExteriorVerschiebung p κ M d where
  frobenius : ⋀[WittVector p κ]^d M →+ ⋀[WittVector p κ]^d M
  frobenius_smul (c : WittVector p κ) (z) : frobenius (c • z) = WittVector.frobenius c • frobenius z
  pow_smul_frobenius_ιMulti (y : Fin d → M) :
    (p : WittVector p κ) ^ (d - 1) • frobenius (exteriorPower.ιMulti _ d y) =
      (p : WittVector p κ) ^ (1 - d) • exteriorPower.ιMulti _ d fun i => F p κ • y i
  frobenius_toAddMonoidHom (z) : frobenius (toAddMonoidHom z) = (p : WittVector p κ) • z
  toAddMonoidHom_frobenius (z) : toAddMonoidHom (frobenius z) = (p : WittVector p κ) • z

variable {p κ M} in
/-- The left `D_κ`-module `⋀ᵈ M`: `λ`, `F`, `V` act by `λ`, `frobenius`, `toAddMonoidHom`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, p. 81-82, prose
(in the proof of Theorem 3.3.1).
Catalogue: ht-con-dieudonn-module-structure-on-the-exterior-power-of-the-dieud. -/
abbrev ExteriorDieudonne.module {d : ℕ} (N : ExteriorDieudonne p κ M d) :
    Module (DieudonneRing p κ) (⋀[WittVector p κ]^d M) :=
  Module.compHom _ (lift (A := AddMonoid.End (⋀[WittVector p κ]^d M))
    (Module.toAddMonoidEnd (WittVector p κ) (⋀[WittVector p κ]^d M)) N.frobenius N.toAddMonoidHom
    (AddMonoidHom.ext fun z => (N.frobenius_toAddMonoidHom z).trans (Nat.cast_smul_eq_nsmul _ _ _))
    (AddMonoidHom.ext fun z => (N.toAddMonoidHom_frobenius z).trans (Nat.cast_smul_eq_nsmul _ _ _))
    (fun c => AddMonoidHom.ext fun z => N.frobenius_smul c z)
    (fun c => AddMonoidHom.ext fun z => by
      show c • N.toAddMonoidHom z = N.toAddMonoidHom (WittVector.frobenius c • z)
      rw [N.map_smul]
      exact congrArg (· • N.toAddMonoidHom z)
        ((WittVector.frobeniusEquiv p κ).symm_apply_apply c).symm))

end DieudonneRing

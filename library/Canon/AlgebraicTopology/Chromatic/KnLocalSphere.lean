import Canon.AlgebraicTopology.Chromatic.MoravaStabilizer.Subgroups
import Canon.CategoryTheory.Triangulated.HomotopyColimit

noncomputable section

open CategoryTheory Limits Opposite Pretriangulated

namespace CategoryTheory.Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {G : Type*} [Group G]

/-- `X` is a finite wedge of suspensions of spectra `Eₙ^{hF}`, `F` finite: a coproduct, with
inclusions `ι`, of finitely many `Eₙ^{hFᵢ}⟦sᵢ⟧` with each `Fᵢ` finite (`r = 0`: a zero object).
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, §3.1, unnumbered, prose.
Catalogue: ht-con-finite-resolution. -/
def IsFiniteFixedPointWedge (hfp : (Subgroup G)ᵒᵖ ⥤ C) : ObjectProperty C := fun X =>
  ∃ (r : ℕ) (F : Fin r → Subgroup G) (s : Fin r → ℤ) (ι : ∀ i, (hfp.obj (op (F i)))⟦s i⟧ ⟶ X),
    (∀ i, Finite (F i)) ∧ Nonempty (IsColimit (Cofan.mk X ι))

/-- A finite resolution of `S` (for the source `S = L_{K(n)}S⁰`) of length `d`, in the precise
form of Barthel–Beaudry's Definition 5.1: a tower
`S ≅ X_d → X_{d-1} → ⋯ → X₀` with `j₀ : E₀ ≅ X₀` and, for `k = 1, …, d`, distinguished triangles
`Σ⁻ᵏEₖ --jₖ--> Xₖ --iₖ--> Xₖ₋₁ --ℓₖ--> Σ(Σ⁻ᵏEₖ)`, each `Eₖ` a finite wedge of suspensions of
`Eₙ^{hF}`, `F ⊆ 𝔾ₙ` finite. The field at `k : Fin d` is the source's index `k + 1`.
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, §3.1, unnumbered, prose.
Catalogue: ht-con-finite-resolution. -/
structure FiniteResolution (hfp : (Subgroup G)ᵒᵖ ⥤ C) (S : C) (d : ℕ) where
  /-- The tower `X₀, …, X_d`. -/
  X : Fin (d + 1) → C
  /-- The pieces `E₀, …, E_d`. -/
  E : Fin (d + 1) → C
  /-- `X_d ≅ S`. -/
  top : X (Fin.last d) ≅ S
  /-- `j₀ : E₀ ≅ X₀`. -/
  j₀ : E 0 ≅ X 0
  /-- `jₖ : Σ⁻ᵏEₖ → Xₖ`. -/
  j (k : Fin d) : (E k.succ)⟦-((k : ℕ) + 1 : ℤ)⟧ ⟶ X k.succ
  /-- `iₖ : Xₖ → Xₖ₋₁`. -/
  i (k : Fin d) : X k.succ ⟶ X k.castSucc
  /-- `ℓₖ : Xₖ₋₁ → Σ(Σ⁻ᵏEₖ)`. -/
  ℓ (k : Fin d) : X k.castSucc ⟶ ((E k.succ)⟦-((k : ℕ) + 1 : ℤ)⟧)⟦(1 : ℤ)⟧
  /-- (a) `Σ⁻ᵏEₖ → Xₖ → Xₖ₋₁ → Σ¹⁻ᵏEₖ` is distinguished. -/
  distinguished (k : Fin d) : Triangle.mk (j k) (i k) (ℓ k) ∈ distTriang C
  /-- (b) each `Eₖ` is a finite wedge of suspensions of `Eₙ^{hF}`. -/
  isWedge (k : Fin (d + 1)) : IsFiniteFixedPointWedge hfp (E k)

end CategoryTheory.Pretriangulated

namespace FormalGroup

variable (p : ℕ) [Fact p.Prime] (n : ℕ)

/-- `p^m 𝔤 = p^m O_{Dₙ}`, the `m`-th lattice of the additive group `𝔤` underlying `O_{Dₙ}`.
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, §6.2, unnumbered.
Catalogue: ht-con-the-p-adic-sphere-s-g-via-the-adjoint-action. -/
def hondaLattice (m : ℕ) : AddSubgroup (hondaMaximalOrder p n) where
  carrier := {x | ∃ y, (p : hondaMaximalOrder p n) ^ m * y = x}
  zero_mem' := ⟨0, mul_zero _⟩
  add_mem' := fun {a b} ha hb => by
    obtain ⟨y, rfl⟩ := ha
    obtain ⟨z, rfl⟩ := hb
    exact ⟨y + z, mul_add _ _ _⟩
  neg_mem' := fun {a} ha => by
    obtain ⟨y, rfl⟩ := ha
    exact ⟨-y, mul_neg _ _⟩

/-- `Sₙ^m ⊆ Sₙ = O_{Dₙ}ˣ`, the units congruent to `1` modulo `ξ^{nm} = p^m`.
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, §6.2, unnumbered.
Catalogue: ht-con-the-p-adic-sphere-s-gn. -/
def hondaCongruenceSubgroup (m : ℕ) : Subgroup (hondaMaximalOrder p n)ˣ where
  carrier := {u | (u : hondaMaximalOrder p n) - 1 ∈ hondaLattice p n m}
  one_mem' := ⟨0, by rw [mul_zero, Units.val_one, sub_self]⟩
  mul_mem' := fun {a b} ha hb => by
    obtain ⟨y, hy⟩ := ha
    show ((a * b : (hondaMaximalOrder p n)ˣ) : hondaMaximalOrder p n) - 1 ∈ hondaLattice p n m
    have e : (a * b : hondaMaximalOrder p n) - b = (a - 1) * b := by rw [sub_mul, one_mul]
    rw [Units.val_mul, ← sub_add_sub_cancel _ (b : hondaMaximalOrder p n), e, ← hy, mul_assoc]
    exact add_mem ⟨y * b, rfl⟩ hb
  inv_mem' := fun {a} ha => by
    obtain ⟨y, hy⟩ := ha
    refine ⟨-((a⁻¹ : (hondaMaximalOrder p n)ˣ) * y : hondaMaximalOrder p n), ?_⟩
    rw [mul_neg, ← mul_assoc, ((Nat.cast_commute p _).pow_left _).eq, mul_assoc, hy, mul_sub,
      Units.inv_mul, mul_one, neg_sub]

/-- `p^{m+1}𝔤 ⊆ p^m𝔤`: the lattice chain decreases (`p^{m+1}y = p^m(py)`).
See more: Barthel–…, Chromatic structures in stable homotopy theory, §6.2, unnumbered.
Catalogue: ht-con-the-p-adic-sphere-s-g-via-the-adjoint-action. -/
theorem hondaLattice_succ_le (m : ℕ) : hondaLattice p n (m + 1) ≤ hondaLattice p n m :=
  fun _ ⟨y, hy⟩ => ⟨p * y, by rw [← mul_assoc, ← pow_succ, hy]⟩

/-- `Sₙ^{m+1} ⊆ Sₙ^m`: the congruence subgroups decrease.
See more: Barthel–…, Chromatic structures in stable homotopy theory, §6.2, unnumbered.
Catalogue: ht-con-the-p-adic-sphere-s-gn. -/
theorem hondaCongruenceSubgroup_succ_le (m : ℕ) :
    hondaCongruenceSubgroup p n (m + 1) ≤ hondaCongruenceSubgroup p n m :=
  fun _ ⟨y, hy⟩ => ⟨p * y, by rw [← mul_assoc, ← pow_succ, hy]⟩

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasCoproductsOfShape ℕ C]

/-- `(Z, φ)` is `S^{𝔾ₙ} = colim_{m,tr} (Σ^∞₊BSₙ^m)^∧_p`: `Z` with `φₘ` is a homotopy colimit
(`IsHomotopyColimit`) of the transfer chain `tr : B(Sₙ^m) → B(Sₙ^{m+1})` along
`Sₙ^{m+1} ⊆ Sₙ^m`, that is, `∐ₘ B(Sₙ^m) --(1 - tr)--> ∐ₘ B(Sₙ^m) --(φₘ)--> Z → Σ∐ₘ B(Sₙ^m)` is
distinguished for some connecting map; `B(H) = (Σ^∞₊BH)^∧_p`.
See more: Barthel–…, Chromatic structures in stable homotopy theory, §6.2, unnumbered.
Catalogue: ht-con-the-p-adic-sphere-s-gn. -/
def IsStabilizerSphere (B : (Subgroup (hondaMaximalOrder p n)ˣ)ᵒᵖ ⥤ C) (Z : C)
    (φ : ∀ m, B.obj (op (hondaCongruenceSubgroup p n m)) ⟶ Z) : Prop :=
  IsHomotopyColimit (X := fun m => B.obj (op (hondaCongruenceSubgroup p n m)))
    (fun m => B.map (homOfLE (hondaCongruenceSubgroup_succ_le p n m)).op) φ

/-- `(Z, φ)` is `S^𝔤 = colim_{m,tr} (Σ^∞₊B(p^m 𝔤))^∧_p`, `𝔤` the additive group of `O_{Dₙ}`
(with the adjoint action of `𝔾ₙ`): `Z` with `φₘ` is a homotopy colimit (`IsHomotopyColimit`) of
the transfer chain `tr : B(p^m𝔤) → B(p^{m+1}𝔤)` along `p^{m+1}𝔤 ⊆ p^m𝔤`, that is,
`∐ₘ B(p^m𝔤) --(1 - tr)--> ∐ₘ B(p^m𝔤) --(φₘ)--> Z → Σ∐ₘ B(p^m𝔤)` is distinguished for some
connecting map.
See more: Barthel–…, Chromatic structures in stable homotopy theory, §6.2, unnumbered.
Catalogue: ht-con-the-p-adic-sphere-s-g-via-the-adjoint-action. -/
def IsAdjointSphere (B : (AddSubgroup (hondaMaximalOrder p n))ᵒᵖ ⥤ C) (Z : C)
    (φ : ∀ m, B.obj (op (hondaLattice p n m)) ⟶ Z) : Prop :=
  IsHomotopyColimit (X := fun m => B.obj (op (hondaLattice p n m)))
    (fun m => B.map (homOfLE (hondaLattice_succ_le p n m)).op) φ

variable (h : (FGL.honda p n).toFormalGroup.HasHeight p n)

/-- `Sₙ ⊆ 𝔾ₙ`, the kernel of `𝔾ₙ → Gal(𝔽_{pⁿ}/𝔽_p)`: the `(σ, f)` with `σ = id`.
See more: Barthel–…, Chromatic structures in stable homotopy theory, Remark 3.4.
Catalogue: ht-con-lk-n-s-0-the-k-n-local-sphere-with-a-root-of-unity-adjoined. -/
def MoravaStabilizer.smallSubgroup : Subgroup (MoravaStabilizer p n h) where
  carrier := {g | FG.Hom.ringHom g.hom = RingHom.id _}
  one_mem' := rfl
  mul_mem' := fun {a b} (ha : FG.Hom.ringHom a.hom = _) (hb : FG.Hom.ringHom b.hom = _) =>
    show (FG.Hom.ringHom b.hom).comp (FG.Hom.ringHom a.hom) = _ by
      simp only [ha, hb, RingHom.id_comp]
  inv_mem' := fun {a} (ha : FG.Hom.ringHom a.hom = _) =>
    show FG.Hom.ringHom a.inv = _ by
      have e : (FG.Hom.ringHom a.hom).comp (FG.Hom.ringHom a.inv) = RingHom.id _ :=
        congrArg FG.Hom.ringHom a.hom_inv_id
      rwa [ha, RingHom.id_comp] at e

variable {p n h} {C : Type*} [Category* C] (hfp : (Subgroup (MoravaStabilizer p n h))ᵒᵖ ⥤ C)

/-- `L_{K(n)}S⁰(ω) = Eₙ^{hSₙ}`, `L_{K(n)}S⁰` with a primitive `(pⁿ - 1)`-th root of unity
adjoined, for `hfp : F ↦ Eₙ^{hF}`.
See more: Barthel–…, Chromatic structures in stable homotopy theory, Remark 3.4.
Catalogue: ht-con-lk-n-s-0-the-k-n-local-sphere-with-a-root-of-unity-adjoined. -/
def MoravaStabilizer.localSphereRootOfUnity : C :=
  hfp.obj (op (smallSubgroup p n h))

/-- The `Gal`-Galois extension `L_{K(n)}S⁰ ≃ Eₙ^{h𝔾ₙ} → Eₙ^{hSₙ} = L_{K(n)}S⁰(ω)`.
See more: Barthel–…, Chromatic structures in stable homotopy theory, Remark 3.4.
Catalogue: ht-con-lk-n-s-0-the-k-n-local-sphere-with-a-root-of-unity-adjoined. -/
def MoravaStabilizer.localSphereRootOfUnityUnit :
    hfp.obj (op ⊤) ⟶ localSphereRootOfUnity hfp :=
  hfp.map (homOfLE le_top).op

/-- The `Sₙ`-Galois extension `L_{K(n)}S⁰(ω) = Eₙ^{hSₙ} → Eₙ^{h1} = Eₙ`.
See more: Barthel–…, Chromatic structures in stable homotopy theory, Remark 3.4.
Catalogue: ht-con-lk-n-s-0-the-k-n-local-sphere-with-a-root-of-unity-adjoined. -/
def MoravaStabilizer.localSphereRootOfUnityToE :
    localSphereRootOfUnity hfp ⟶ hfp.obj (op ⊥) :=
  hfp.map (homOfLE bot_le).op

end FormalGroup

import Canon.Algebra.Module.GradedModule.Filtration.Defs
import Canon.Algebra.Module.GradedModule.TensorHom
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Flat.Basic


open scoped TensorProduct DirectSum

namespace GradedModule

variable (R : Type*) [Ring R] (A B : ℤ → Type*) [∀ n, AddCommGroup (A n)]
  [∀ n, Module R (A n)] [∀ n, AddCommGroup (B n)] [∀ n, Module R (B n)]

namespace Filtration

variable {R A B}

def trivial : Filtration R A where
  piece p _ := if 0 ≤ p then ⊤ else ⊥
  mono p q h n := by
    dsimp only
    split_ifs with hp hq <;> first | exact le_rfl | exact bot_le | omega

def IsComplete (F : Filtration R A) : Prop :=
  ∀ n : ℤ, (⨆ p, F.piece p n) = ⊤ ∧
    ∀ x : ∀ p, A n ⧸ F.piece p n,
      (∀ p q (h : p ≤ q), Submodule.factor (F.mono h n) (x p) = x q) →
      ∃! a : A n, ∀ p, Submodule.Quotient.mk a = x p

def IsFlat {R : Type*} [CommRing R] {A : ℤ → Type*} [∀ n, AddCommGroup (A n)]
    [∀ n, Module R (A n)] (F : Filtration R A) : Prop :=
  ∀ p n, Module.Flat R (A n ⧸ F.piece p n)

def IsSplit (F : Filtration R A) : Prop :=
  ∀ p n, ∃ s : A n ⧸ F.piece p n →ₗ[R] A n, (F.piece p n).mkQ ∘ₗ s = LinearMap.id

/-- The associated bigraded module `E⁰A` of a filtered graded module `A`: its piece in bidegree
`(p, q)` is the part of degree `p + q` of the quotient `F_pA / F_{p-1}A`, that is, the quotient of
`F_pA_{p+q}` by its submodule `F_{p-1}A_{p+q}`.

Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, p.447.
See more: May, Hopf algebra notes (Bialgebras and Hopf algebras, Chapters 1-4), Ch. 1, §1; May, A primer
on spectral sequences
Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, p.510.
See more: May, Hopf algebra notes (Bialgebras and Hopf algebras, Chapters 1-4), Ch. 1, §1; May, A primer
on spectral sequences
See more: rasmussen-slice-genus p.6
Convention: this is `E⁰` of any increasing filtration of a graded module over any ring, given by its pieces, one for each pair `(p, q)` of integers; the passage applies it to the filtration `F_pH_*(A)` of the homology of a filtered complex `A`, which is `ChainComplex.Filtration.homologyFiltration`. -/
abbrev associatedGraded (F : Filtration R A) (pq : ℤ × ℤ) : Type _ :=
  F.piece pq.1 (pq.1 + pq.2) ⧸
    (F.piece (pq.1 - 1) (pq.1 + pq.2)).comap (F.piece pq.1 (pq.1 + pq.2)).subtype

/-- The map `E⁰f : E⁰A → E⁰B` of associated bigraded modules induced by a map `f : A → B` of
filtered graded modules, that is, by linear maps `f n : A n → B n`, one in each degree, with
`f(F_pA) ⊆ F_pB` for every `p`: in bidegree `(p, q)` it sends the class of `x ∈ F_pA_{p+q}` in
`F_pA_{p+q} / F_{p-1}A_{p+q}` to the class of `f x`.

Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, p.447.
See more: May, Hopf algebra notes, Ch. 1, §1
Convention: the bigraded map is given by its components, one linear map for each bidegree; the ring may be any ring and the graded modules may be nonzero in negative degrees, the usual case being a commutative ring and modules that vanish in negative degrees. -/
def associatedGradedMap (F : Filtration R A) (G : Filtration R B) (f : ∀ n, A n →ₗ[R] B n)
    (hf : ∀ p n, F.piece p n ≤ (G.piece p n).comap (f n)) (pq : ℤ × ℤ) :
    F.associatedGraded pq →ₗ[R] G.associatedGraded pq :=
  Submodule.mapQ _ _ ((f _).restrict (hf _ _)) fun x hx => by
    simp only [Submodule.mem_comap, Submodule.subtype_apply, LinearMap.coe_restrict_apply] at hx ⊢
    exact hf _ _ hx

def tensor {R : Type*} [CommRing R] {A B : ℤ → Type*} [∀ n, AddCommGroup (A n)]
    [∀ n, Module R (A n)] [∀ n, AddCommGroup (B n)] [∀ n, Module R (B n)]
    (F : Filtration R A) (G : Filtration R B) : Filtration R (Tensor R A B) where
  piece p n := ⨆ (ij : {ij : ℤ × ℤ // ij.1 + ij.2 = p}) (kl : {kl : ℤ × ℤ // kl.1 + kl.2 = n}),
    LinearMap.range (DirectSum.lof R _
      (fun kl : {kl : ℤ × ℤ // kl.1 + kl.2 = n} => A kl.1.1 ⊗[R] B kl.1.2) kl ∘ₗ
      TensorProduct.map (F.piece ij.1.1 kl.1.1).subtype (G.piece ij.1.2 kl.1.2).subtype)
  mono p q h n := iSup₂_le fun ij kl => by
    refine le_iSup₂_of_le (⟨(ij.1.1 + (q - p), ij.1.2), by have := ij.2; dsimp only at *; omega⟩ :
      {ij : ℤ × ℤ // ij.1 + ij.2 = q}) kl ?_
    have hF := F.mono (show ij.1.1 ≤ ij.1.1 + (q - p) by omega) kl.1.1
    have e : TensorProduct.map (F.piece ij.1.1 kl.1.1).subtype (G.piece ij.1.2 kl.1.2).subtype =
        TensorProduct.map (F.piece (ij.1.1 + (q - p)) kl.1.1).subtype
          (G.piece ij.1.2 kl.1.2).subtype ∘ₗ
        TensorProduct.map (Submodule.inclusion hF) LinearMap.id := by
      rw [← TensorProduct.map_comp, Submodule.subtype_comp_inclusion, LinearMap.comp_id]
    rw [e, ← LinearMap.comp_assoc]
    exact LinearMap.range_comp_le_range _ _

end Filtration

end GradedModule

import Canon.AlgebraicTopology.Quasicategory.Algebra.LeftModule.Free
import Canon.AlgebraicTopology.Quasicategory.Algebra.Bimodule.Basic
import Canon.Published3.SimplicialSet.InvertiblePathSpace
import Mathlib.CategoryTheory.Monoidal.Bimod


universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial

noncomputable section

namespace CategoryTheory

inductive BM.Color : Type where
  | aMinus | m | aPlus
deriving DecidableEq

def BM.Color.bounds (c : BM.Color) : Fin 2 × Fin 2 :=
  match c with
  | .aMinus => (0, 0)
  | .m => (0, 1)
  | .aPlus => (1, 1)

def BM.IsColoring {I : Type} (X : I → BM.Color) (Y : BM.Color) (l : List I) : Prop :=
  BM.chain Y.bounds.1 (l.map fun i => (X i).bounds) = some Y.bounds.2

def BM.Mul (I : Type) [Finite I] (X : I → BM.Color) (Y : BM.Color) : Type :=
  {l : List I // l.Nodup ∧ (∀ i, i ∈ l) ∧ BM.IsColoring X Y l}

def BM.Mul.toAssoc {I : Type} [Finite I] {X : I → BM.Color} {Y : BM.Color} (φ : BM.Mul I X Y) :
    {l : List I // l.Nodup ∧ ∀ i, i ∈ l} :=
  ⟨φ.1, φ.2.1, φ.2.2.1⟩

def BM.operad : ColoredOperad.{0, 0} where
  Color := BM.Color
  Mul := BM.Mul
  str :=
    { relabel := fun {I I'} _ _ {X Y} e φ => ⟨φ.1.map e.symm, φ.2.1.map e.symm.injective,
        fun i => List.mem_map.2 ⟨e i, φ.2.2.1 _, e.symm_apply_apply i⟩, by
          have h := φ.2.2.2; unfold BM.IsColoring at h ⊢
          refine Eq.trans (congrArg (BM.chain _) ?_) h
          rw [List.map_map]
          exact List.map_congr_left fun i _ => congrArg (fun i => (X i).bounds)
            (e.apply_symm_apply i)⟩
      id := fun X => ⟨[PUnit.unit], List.nodup_singleton _, fun _ => List.mem_singleton.2 rfl,
        by unfold BM.IsColoring; cases X <;> decide⟩
      comp := fun {J} _ {I} _ {X Y Z} φ ω =>
        ⟨ω.1.flatMap fun j => (φ j).1.map (Sigma.mk j), by
          refine List.nodup_flatMap.2 ⟨fun j _ => (φ j).2.1.map sigma_mk_injective,
            ω.2.1.imp fun hab x hx hy => ?_⟩
          obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
          obtain ⟨_, -, h⟩ := List.mem_map.1 hy
          exact hab (congrArg Sigma.fst h).symm,
        fun x => List.mem_flatMap.2 ⟨x.1, ω.2.2.1 _, List.mem_map.2 ⟨x.2, (φ x.1).2.2.1 _, rfl⟩⟩,
        by
          suffices ∀ (L : List J) (a b : Fin 2), BM.chain a (L.map fun j => (Y j).bounds) = some b →
              BM.chain a ((L.flatMap fun j => (φ j).1.map (Sigma.mk j)).map
                fun p => (X p.1 p.2).bounds) = some b from this _ _ _ ω.2.2.2
          intro L
          induction L with
          | nil => exact fun _ _ h => h
          | cons j L ih =>
            intro a b h
            have hf : BM.chain (Y j).bounds.1 (((φ j).1.map (Sigma.mk j)).map
                fun p => (X p.1 p.2).bounds) = some (Y j).bounds.2 := by
              rw [List.map_map]; exact (φ j).2.2.2
            simp only [BM.chain, List.map_cons, List.foldlM_cons] at h
            split_ifs at h with ha
            · subst ha; rw [BM.chain] at hf
              rw [List.flatMap_cons, List.map_append, BM.chain, List.foldlM_append, hf]
              exact ih _ _ h
            · simp only [Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at h⟩
      relabel_refl := fun φ => Subtype.ext (List.map_id _)
      relabel_trans := fun e f φ => Subtype.ext (by
        change (φ.1.map f.symm).map e.symm = φ.1.map (e.trans f).symm
        rw [List.map_map]; rfl)
      id_comp := fun ω => Subtype.ext (by
        change ω.1.flatMap (fun j => [⟨j, PUnit.unit⟩]) = ω.1.map (Equiv.sigmaPUnit _).symm
        induction ω.1 with
        | nil => rfl
        | cons j l ih => rw [List.flatMap_cons, List.map_cons, ih]; rfl)
      comp_id := fun φ => Subtype.ext (List.flatMap_singleton _ _)
      comp_assoc := fun φ χ ω => Subtype.ext (by
        simp only [List.map_flatMap, List.flatMap_assoc, List.flatMap_map, List.map_map,
          Function.comp_def]; rfl)
      comp_relabel_outer := fun {J J'} _ _ {I} _ {X Y Z} e φ ω => Subtype.ext (by
        change (ω.1.map e.symm).flatMap (fun j' => (φ (e j')).1.map (Sigma.mk j')) =
          (ω.1.flatMap fun j => (φ j).1.map (Sigma.mk j)).map (Equiv.sigmaCongrLeft e).symm
        have key : ∀ (j₀ : J') (j : J), e j₀ = j → (φ (e j₀)).1.map (Sigma.mk j₀) =
            (φ j).1.map ((Equiv.sigmaCongrLeft e).symm ∘ Sigma.mk j) := by
          rintro j₀ _ rfl
          exact List.map_congr_left fun i _ =>
            ((Equiv.sigmaCongrLeft e).symm_apply_apply ⟨j₀, i⟩).symm
        simp only [List.map_flatMap, List.flatMap_map, List.map_map]
        exact List.flatMap_congr fun j _ => key _ _ (e.apply_symm_apply j))
      comp_relabel_inner := fun e φ ω => Subtype.ext (by
        simp only [List.map_flatMap, List.map_map]; rfl) }

def BM.ofColor (c : BM.Color) : BM :=
  ⟨1, fun _ => c.bounds.1, fun _ => c.bounds.2, fun _ => by cases c <;> decide⟩

end CategoryTheory

namespace SSet

abbrev bmVertex (x : BM) : bmNerve.{u} _⦋0⦌ := ULift.up (ComposableArrows.mk₀ x)

variable {C : SSet.{u}} (q : C ⟶ bmNerve.{u})

abbrev bmAlgebraPart (c : Fin 2) : SSet.{u} := pullback q (bmAlgColour c)

abbrev bmAlgebraProj (c : Fin 2) : bmAlgebraPart q c ⟶ assNerve.{u} := pullback.snd _ _

abbrev bmColorFiber (c : BM.Color) : SSet.{u} := fiber q (bmVertex (BM.ofColor c))

def bmBimoduleObjects : (relativeFunctorSpace (𝟙 bmNerve.{u}) q).Subcomplex :=
  edgePreservingFunctors _ q (IsInertOver bmProj) (IsInertOver (q ≫ bmProj))

def bmSideAlgebras (c : Fin 2) : (relativeFunctorSpace (bmAlgColour c) q).Subcomplex :=
  edgePreservingFunctors _ q (IsInertOver assProj) (IsInertOver (q ≫ bmProj))

def bmBimoduleRestrict : (bmBimoduleObjects q : SSet.{u}) ⟶
    relativeFunctorSpace (bmAlgColour 0) q ⊗ relativeFunctorSpace (bmAlgColour 1) q :=
  (bmBimoduleObjects q).ι ≫ lift (relativeFunctorSpace.precomp _ (Category.comp_id _) q)
    (relativeFunctorSpace.precomp _ (Category.comp_id _) q)

/-- The `A`-`B`-bimodules: bimodules with an invertible edge from their pair of algebras to
`(A, B)`.  The two algebras of a bimodule have the same value at `⟨0⟩`, so the bimodules whose
algebras are `A` and `B` themselves would not do. -/
abbrev bmBimodulesOver (A : (bmSideAlgebras q 0 : SSet.{u}) _⦋0⦌)
    (B : (bmSideAlgebras q 1 : SSet.{u}) _⦋0⦌) : SSet.{u} :=
  fiber (Published3.InvertiblePathSpace.finish (bmBimoduleRestrict q))
    ((bmSideAlgebras q 0).ι.app _ A, (bmSideAlgebras q 1).ι.app _ B)

def IsBitensored : Prop :=
  IsFibrationOfOperads bmProj q ∧ IsCocartesianFibration q

end SSet

import Canon.AlgebraicTopology.Quasicategory.Operad.MonoidalStructure
import Canon.AlgebraicTopology.Quasicategory.Operad.Cartesian
import Canon.AlgebraicTopology.Quasicategory.SimplicialTools

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial

noncomputable section

namespace CategoryTheory.FinPointed

def withSubsetSection : FinPointed ⥤ GammaTimes where
  obj n := ⟨n, Set.univ⟩
  map α := ⟨α, fun i _ _ _ => Set.mem_univ i⟩

end CategoryTheory.FinPointed

namespace SSet

variable {O : SSet.{u}}

def IsCartesianSymmetricMonoidal (p : O ⟶ finPointedNerve.{u}) : Prop :=
  IsSymmetricMonoidalInfinityCategory p ∧
    ∀ (T : TensorFunctor p) (one : Color p), IsMonoidalUnitObject p ((underlyingι p).app _ one) →
      IsProductCone (Fan.mk (f := (Fin.elim0 : Fin 0 → hoFunctor.obj (underlyingCategory p)))
        (hoObj one) fun i => i.elim0) ∧
      ∀ (c d : Color p) (t : Edge d one) (t' : Edge c one)
        (l : Edge (T.tensor.app _ (c, one)) c) (r : Edge (T.tensor.app _ (one, d)) d),
        IsEquivalenceEdge l.edge → IsEquivalenceEdge r.edge →
        IsProductCone (BinaryFan.mk
          (Truncated.HomotopyCategory.homMk ((Edge.ofTruncated ((Edge.id c).toTruncated.tensor
            t.toTruncated) : Edge (X := underlyingCategory p ⊗ underlyingCategory p) (c, d)
              (c, one)).map T.tensor).toTruncated ≫ Truncated.HomotopyCategory.homMk l.toTruncated)
          (Truncated.HomotopyCategory.homMk ((Edge.ofTruncated (t'.toTruncated.tensor
            (Edge.id d).toTruncated) : Edge (X := underlyingCategory p ⊗ underlyingCategory p)
              (c, d) (one, d)).map T.tensor).toTruncated ≫
            Truncated.HomotopyCategory.homMk r.toTruncated))

def IsCocartesianSymmetricMonoidal (p : O ⟶ finPointedNerve.{u}) : Prop :=
  IsSymmetricMonoidalInfinityCategory p ∧
    ∀ (T : TensorFunctor p) (one : Color p), IsMonoidalUnitObject p ((underlyingι p).app _ one) →
      (∀ K : SSet.{u}, Nonempty (IsColimit ((hoFunctor.map (curry (snd K _))).toFunctor.mapCocone
        (Cofan.mk (f := (Fin.elim0 : Fin 0 → hoFunctor.obj (underlyingCategory p)))
          (hoObj one) fun i => i.elim0)))) ∧
      ∀ (c d : Color p) (t : Edge one d) (t' : Edge one c)
        (l : Edge c (T.tensor.app _ (c, one))) (r : Edge d (T.tensor.app _ (one, d))),
        IsEquivalenceEdge l.edge → IsEquivalenceEdge r.edge →
        ∀ K : SSet.{u}, Nonempty (IsColimit ((hoFunctor.map (curry (snd K _))).toFunctor.mapCocone
          (BinaryCofan.mk
            (Truncated.HomotopyCategory.homMk l.toTruncated ≫
              Truncated.HomotopyCategory.homMk ((Edge.ofTruncated ((Edge.id c).toTruncated.tensor
                t.toTruncated) : Edge (X := underlyingCategory p ⊗ underlyingCategory p)
                  (c, one) (c, d)).map T.tensor).toTruncated)
            (Truncated.HomotopyCategory.homMk r.toTruncated ≫
              Truncated.HomotopyCategory.homMk ((Edge.ofTruncated (t'.toTruncated.tensor
                (Edge.id d).toTruncated) : Edge (X := underlyingCategory p ⊗ underlyingCategory p)
                  (one, d) (c, d)).map T.tensor).toTruncated))))

end SSet

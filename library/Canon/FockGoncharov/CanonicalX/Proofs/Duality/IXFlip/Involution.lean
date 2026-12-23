import Canon.FockGoncharov.CanonicalX
import Canon.FockGoncharov.DecorationInvolution

/-!
# The canonical function as the image of the function of the curves

A homomorphism of fields commutes with the function of the curves of an `X`-point. So the
canonical function is the image of the function of the curves under the involution of the holes
that the point reverses.
-/

namespace ConjectureProofs.FGDuality.IXFlip

open FockGoncharov FockGoncharov.TrivalentRibbonGraph FockGoncharov.XTropicalPoint

variable {E K L : Type*} [DecidableEq E] [Field K] [Field L] {Γ : TrivalentRibbonGraph E}
  (l : XTropicalPoint Γ) (f : K →+* L) (a : E → K)

omit [DecidableEq E] in
/-- A homomorphism of fields commutes with the matrix of a diagonal passage. -/
theorem mapMatrix_aCross (e : E) :
    f.mapMatrix (aCross a e) = aCross (fun e => f (a e)) e := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [aCross]

/-- A homomorphism of fields commutes with the transport along a leaf. -/
theorem mapMatrix_transport (s : (E × Bool) × ℤ) (n : ℕ) :
    f.mapMatrix (l.transport a s n) = l.transport (fun e => f (a e)) s n := by
  unfold XTropicalPoint.transport
  rw [map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
  have h : ∀ v : (E × Bool) × ℤ, f.mapMatrix (aCorner (cornerTerm Γ a v)) =
      aCorner (cornerTerm Γ (fun e => f (a e)) v) := by
    intro v
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [aCorner, cornerTerm, apply_ite f]
  simp only [Function.comp_apply, stepMatrix, map_mul, apply_ite f.mapMatrix, map_one,
    mapMatrix_aCross, h]

variable [Fintype E]

/-- A homomorphism of fields commutes with the function of the curves. -/
theorem map_curveValue : f (l.curveValue a) = l.curveValue (fun e => f (a e)) := by
  classical
  have hF : ∀ {N : Type _} (S : Finset ((E × Bool) × ℤ)) (nm : (E × Bool) × ℤ → N)
      (v : (E × Bool) × ℤ → K) (v' : (E × Bool) × ℤ → L), (∀ s, f (v s) = v' s) →
      f (∏ p ∈ S.image (fun s => (nm s, v s)), p.2) =
        ∏ p ∈ S.image (fun s => (nm s, v' s)), p.2 := by
    intro N S nm v v' h
    have e : S.image (fun s => (nm s, v' s)) =
        (S.image fun s => (nm s, v s)).image (Prod.map id f) := by
      rw [Finset.image_image]
      exact Finset.image_congr fun s _ => by simp [h]
    rw [map_prod, e]
    refine (Finset.prod_image (f := Prod.snd) (g := Prod.map id f) fun x _ y _ hxy => ?_).symm
    exact Prod.ext (congrArg Prod.fst hxy :) (f.injective (congrArg Prod.snd hxy :))
  have ht : ∀ M : Matrix (Fin 2) (Fin 2) K, f M.trace = (f.mapMatrix M).trace := fun M => by
    simp [Matrix.trace_fin_two]
  unfold XTropicalPoint.curveValue
  rw [map_mul]
  congr 1
  · convert hF l.closed (fun s => routeClass (l.route s))
      (fun s => Matrix.trace (l.transport a s (Function.minimalPeriod l.next s) ^ l.mult s))
      (fun s => Matrix.trace
        (l.transport (fun e => f (a e)) s (Function.minimalPeriod l.next s) ^ l.mult s))
      fun s => by rw [ht, map_pow, mapMatrix_transport]
  · convert hF l.initial (fun s => s(s, l.rev (l.lastSwitch s)))
      (fun s => (l.transport a s (l.lastTime s) * aCross a (l.lastSwitch s).1.1) 0 1)
      (fun s => (l.transport (fun e => f (a e)) s (l.lastTime s) *
        aCross (fun e => f (a e)) (l.lastSwitch s).1.1) 0 1)
      fun s => by
        rw [← mapMatrix_transport l f a, ← mapMatrix_aCross f a, ← map_mul]
        rfl

/-- The canonical function of an `X`-point is the image of the function of its curves under the
involution of the holes with the orientation opposite to that of the surface. -/
theorem canonicalX_eq_decorationInvolution :
    canonicalX Γ l = decorationInvolution Γ l.reversedHoles (l.curveValue coord) := by
  show l.curveValue (twist Γ l.reversedHoles coord) =
    (decorationInvolution Γ l.reversedHoles).toRingHom (l.curveValue coord)
  rw [map_curveValue]
  exact congrArg l.curveValue (funext fun e => (rescaleSubst_coord Γ l.reversedHoles e).symm)

end ConjectureProofs.FGDuality.IXFlip

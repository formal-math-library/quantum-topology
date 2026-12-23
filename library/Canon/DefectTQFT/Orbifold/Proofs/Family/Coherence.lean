import Canon.DefectTQFT.Orbifold.Proofs.Family.Sum
import Canon.DefectTQFT.Orbifold.Proofs.Family.Signs

/-!
# Triangulations of the coherence bordisms

A disjoint union of cylinders, relabelled at the outgoing end, represents the associator, the
unitors or the symmetry of the bordism category. Triangulations of the cylinders give
triangulations of these bordisms with full ends, with the signs of the parts.

## Main definitions

* `DefectTQFT.EndIso.symm`, `DefectTQFT.FullEndsTriangulation.relabelOut`
* `DefectTQFT.FullEndsTriangulation.associator`, `leftUnitor`, `rightUnitor`

## Main results

* `DefectTQFT.FullEndsTriangulation.sign_eq_of_map`, `sum_sign_inlV`, `sum_sign_inrV`
* `DefectTQFT.mk_associator`, `DefectTQFT.mk_leftUnitor`, `DefectTQFT.mk_rightUnitor`,
  `DefectTQFT.mk_braiding`: the classes.
-/

open Set Function AbstractSimplicialComplex CategoryTheory MonoidalCategory
open BordismB.ClosedOrientedManifold
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT

/-- A correspondence read backwards, along a map inverse to the one it covers. -/
def EndIso.symm {X' X : Type*} [TopologicalSpace X'] [TopologicalSpace X]
    {T' : TriangulationB X'} {T : TriangulationB X} {φ : X' → X} (E : EndIso T' T φ) (ψ : X → X')
    (hψ : ∀ x, ψ (φ x) = x) : EndIso T T' ψ where
  e := E.e.symm
  mem_iff s := by
    rw [← E.mem_iff, Finset.image_image]
    simp [Function.comp_def]
  apply y y' h := by
    rw [E.apply y' y fun v => by rw [← h, E.e.symm_apply_apply], hψ]

namespace FullEndsTriangulation

variable {m : ℕ} {M N P M' N' : BordismB.ClosedOrientedManifold m} {W : BordismB M N}
  {W' : BordismB M' N'} {T₀ : TriangulationB M.carrier} {T₁ : TriangulationB N.carrier}
  {T₀' : TriangulationB M'.carrier} {T₁' : TriangulationB N'.carrier}

/-- A triangulation with full ends, with another parametrisation of the outgoing end along which
the vertices of that end keep their order. -/
def relabelOut (A : FullEndsTriangulation W T₀ T₁) (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P.carrier)
    (hg : N.orientation.Preserves P.orientation g) {T : TriangulationB P.carrier}
    {φ : P.carrier → N.carrier} (E : EndIso T T₁ φ) (hφ : ∀ x, g.symm x = φ x)
    (hE : StrictMono fun v => A.ι₁ (E.e v)) : FullEndsTriangulation (W.relabelOut g hg) T₀ T where
  T := A.T
  isOfClass := A.isOfClass
  ι₀ := A.ι₀
  ι₁ v := A.ι₁ (E.e v)
  strictMono₀ := A.strictMono₀
  strictMono₁ := hE
  mem_iff₀ := A.mem_iff₀
  mem_iff₁ s := by
    have h := (A.mem_iff₁ (s.image E.e)).trans (E.mem_iff s)
    rwa [Finset.image_image] at h
  ne a _ := A.ne a _
  notMem a _ := A.notMem a _
  apply₀ := A.apply₀
  apply₁ y y' h := by
    obtain ⟨z, hz⟩ := HQFT.StateSum.exists_extend_mem_stdRealization E.e.injective
      (fun s hs => (E.mem_iff s).2 hs) y
    have hzv : ∀ v, z.1 (E.e v) = y.1 v := fun v =>
      (congrFun hz _).trans (E.e.injective.extend_apply _ _ v)
    have hy' : ∀ v, y'.1 (A.ι₁ v) = z.1 v := fun v => by
      rw [← E.e.apply_symm_apply v, hzv]
      exact h _
    exact (A.apply₁ z y' hy').trans
      (congrArg W.outEnd ((E.apply y z hzv).trans (hφ (T.toHomeomorph y)).symm))

/-- Relabelling keeps the signs. -/
theorem relabelOut_sign (A : FullEndsTriangulation W T₀ T₁)
    (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P.carrier) (hg : N.orientation.Preserves P.orientation g)
    {T : TriangulationB P.carrier} {φ : P.carrier → N.carrier} (E : EndIso T T₁ φ)
    (hφ : ∀ x, g.symm x = φ x) (hE : StrictMono fun v => A.ι₁ (E.e v)) :
    (A.relabelOut g hg E hφ hE).sign = A.sign :=
  A.isOfClass.signs_unique A.isFundamentalCycle_sign
    (A.relabelOut g hg E hφ hE).isFundamentalCycle_sign

/-- An injective orientation preserving map of bordisms carried by an increasing map of vertices
keeps the signs. -/
theorem sign_eq_of_map (A : FullEndsTriangulation W T₀ T₁)
    (C : FullEndsTriangulation W' T₀' T₁') {f : W.carrier → W'.carrier}
    (hf : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) 1 f) (hinj : Injective f)
    (ho : W.orientation.Preserves W'.orientation f) {γ : Fin A.T.numVertices → Fin C.T.numVertices}
    (hγ : StrictMono γ)
    (happly : ∀ (y : A.T.complex.stdRealization) (y' : C.T.complex.stdRealization),
      (∀ v, y'.1 (γ v) = y.1 v) → C.T.toHomeomorph y' = f (A.T.toHomeomorph y))
    {s : A.T.Simplex (m + 1)} {s' : C.T.Simplex (m + 1)} (h : s'.1 = s.1.image γ) :
    C.sign s' = A.sign s :=
  A.isOfClass.sign_eq_of_injective C.isOfClass A.isFundamentalCycle_sign C.isFundamentalCycle_sign
    hf hinj (fun x _ => ho x) (TriangulationB.toSingular_eq_comp hγ happly s s' h)

/-- The signs of the first part of a disjoint union are its own. -/
theorem sum_sign_inlV (A : FullEndsTriangulation W T₀ T₁)
    (B : FullEndsTriangulation W' T₀' T₁') {s : A.T.Simplex (m + 1)}
    {s' : (A.sum B).T.Simplex (m + 1)} (h : s'.1 = s.1.image inlV) :
    (A.sum B).sign s' = A.sign s :=
  A.sign_eq_of_map (A.sum B) ContMDiff.inl Sum.inl_injective
    (Manifold.Orientation.preserves_inl _ _) strictMono_inlV sum_apply_inlV h

/-- The signs of the second part of a disjoint union are its own. -/
theorem sum_sign_inrV (A : FullEndsTriangulation W T₀ T₁)
    (B : FullEndsTriangulation W' T₀' T₁') {s : B.T.Simplex (m + 1)}
    {s' : (A.sum B).T.Simplex (m + 1)} (h : s'.1 = s.1.image inrV) :
    (A.sum B).sign s' = B.sign s :=
  B.sign_eq_of_map (A.sum B) ContMDiff.inr Sum.inr_injective
    (Manifold.Orientation.preserves_inr _ _) strictMono_inrV sum_apply_inrV h

variable {X Y Z : BordismB.ClosedOrientedManifold m}

/-- The triangulation of the associator bordism from triangulations of three cylinders. -/
def associator {T : TriangulationB X.carrier} {U : TriangulationB Y.carrier}
    {V : TriangulationB Z.carrier} (A : FullEndsTriangulation (BordismB.cylinder X) T T)
    (B : FullEndsTriangulation (BordismB.cylinder Y) U U)
    (C : FullEndsTriangulation (BordismB.cylinder Z) V V) :
    FullEndsTriangulation
      ((((BordismB.cylinder X).sum (BordismB.cylinder Y)).sum (BordismB.cylinder Z)).relabelOut
        (sumAssoc X Y Z) (preserves_sumAssoc X Y Z))
      ((T.sum U).sum V) (T.sum (U.sum V)) :=
  ((A.sum B).sum C).relabelOut (T := T.sum (U.sum V)) (sumAssoc X Y Z) (preserves_sumAssoc X Y Z)
    ((sumAssocEndIso T U V).symm (Equiv.sumAssoc _ _ _).symm (Equiv.symm_apply_apply _))
    (fun x => by rcases x with x | x | x <;> rfl)
    (((A.sum B).sum C).strictMono₁.comp fun _ _ h => h)

/-- The triangulation of the bordism of the left unitor. -/
def leftUnitor {T : TriangulationB X.carrier} {E : TriangulationB (empty m).carrier}
    (A : FullEndsTriangulation (BordismB.cylinder (empty m)) E E)
    (B : FullEndsTriangulation (BordismB.cylinder X) T T) :
    FullEndsTriangulation
      (((BordismB.cylinder (empty m)).sum (BordismB.cylinder X)).relabelOut
        (emptySum X) (preserves_emptySum X))
      (E.sum T) T :=
  (A.sum B).relabelOut (T := T) (emptySum X) (preserves_emptySum X) (emptySumEndIso E T)
    (fun _ => rfl)
    ((A.sum B).strictMono₁.comp strictMono_inrV)

/-- The triangulation of the bordism of the right unitor. -/
def rightUnitor {T : TriangulationB X.carrier} {E : TriangulationB (empty m).carrier}
    (A : FullEndsTriangulation (BordismB.cylinder X) T T)
    (B : FullEndsTriangulation (BordismB.cylinder (empty m)) E E) :
    FullEndsTriangulation
      (((BordismB.cylinder X).sum (BordismB.cylinder (empty m))).relabelOut
        (sumEmpty X) (preserves_sumEmpty X))
      (T.sum E) T :=
  (A.sum B).relabelOut (T := T) (sumEmpty X) (preserves_sumEmpty X) (sumEmptyEndIso T E)
    (fun _ => rfl)
    ((A.sum B).strictMono₁.comp strictMono_inlV)

end FullEndsTriangulation

section Classes

variable {m : ℕ} (X Y Z : BordismB.ClosedOrientedManifold m)

/-- The class of the associator bordism. -/
theorem mk_associator :
    BordismB.Hom.mk
      ((((BordismB.cylinder X).sum (BordismB.cylinder Y)).sum (BordismB.cylinder Z)).relabelOut
        (sumAssoc X Y Z) (preserves_sumAssoc X Y Z)) = (α_ X Y Z).hom :=
  congrArg (fun f => BordismB.Hom.relabelOut f (sumAssoc X Y Z) (preserves_sumAssoc X Y Z))
    ((congrArg (fun f => BordismB.Hom.tensor f (BordismB.Hom.id Z))
      (BordismB.Hom.id_tensor_id X Y)).trans (BordismB.Hom.id_tensor_id (X.sum Y) Z))

/-- The class of the bordism of the left unitor. -/
theorem mk_leftUnitor :
    BordismB.Hom.mk (((BordismB.cylinder (empty m)).sum (BordismB.cylinder X)).relabelOut
        (emptySum X) (preserves_emptySum X)) = (λ_ X).hom :=
  congrArg (fun f => BordismB.Hom.relabelOut f (emptySum X) (preserves_emptySum X))
    (BordismB.Hom.id_tensor_id (empty m) X)

/-- The class of the bordism of the right unitor. -/
theorem mk_rightUnitor :
    BordismB.Hom.mk (((BordismB.cylinder X).sum (BordismB.cylinder (empty m))).relabelOut
        (sumEmpty X) (preserves_sumEmpty X)) = (ρ_ X).hom :=
  congrArg (fun f => BordismB.Hom.relabelOut f (sumEmpty X) (preserves_sumEmpty X))
    (BordismB.Hom.id_tensor_id X (empty m))

/-- The class of the bordism of the symmetry. -/
theorem mk_braiding :
    BordismB.Hom.mk (((BordismB.cylinder X).sum (BordismB.cylinder Y)).relabelOut
        (sumComm X Y) (preserves_sumComm X Y)) = (β_ X Y).hom :=
  congrArg (fun f => BordismB.Hom.relabelOut f (sumComm X Y) (preserves_sumComm X Y))
    (BordismB.Hom.id_tensor_id X Y)

end Classes

end DefectTQFT

end

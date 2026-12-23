import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.PushCorner
import Canon.Lemmas.DerivedGeometry.ProperPushforward.DiagonalPoints
import Canon.Lemmas.DerivedGeometry.ProperPushforward.DiagonalTor

/-!
# The homology over the diagonal at a smooth affine open

Let `X` lie over a point of a field of characteristic zero, `D` be the diagonal of the self fibre
product, and `y` a dg point at an affine open whose algebra `R` has no higher homology, with
`H₀(R)` of finite type and a basis of differentials by exact ones.  At a strongly initial point of
the replacement of `D` under `D y` the algebra has for homology the exterior algebra over
`H₀(R)` on `d` classes of degree one.

## Main results

* `DerivedGeometry.Prestack.exists_diagonal_homology`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat CommDGAlgCat ProperPushforward
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- Maps bijective on homology are bijective on `H₀`. -/
theorem IsHomologyBijective.bijective_homologyZeroMap {A B : CommDGAlgCat.{u} k} {f : A ⟶ B}
    (hf : IsHomologyBijective f) : Function.Bijective (homologyZeroMap f) :=
  ⟨fun x y h => Subtype.ext (congrArg Subtype.val
    ((bijective_homologyModuleMap_of_isHomologyBijective hf 0).1 (a₁ := ⟨x.1, x.2⟩)
      (a₂ := ⟨y.1, y.2⟩) (Subtype.ext (congrArg Subtype.val h))) :),
    fun y => by
      obtain ⟨x, hx⟩ := (bijective_homologyModuleMap_of_isHomologyBijective hf 0).2 ⟨y.1, y.2⟩
      exact ⟨⟨x.1, x.2⟩, Subtype.ext (congrArg Subtype.val hx :)⟩⟩

/-- Maps bijective on homology carry exterior homology to exterior homology. -/
theorem IsHomologyBijective.exterior_transfer {A B : CommDGAlgCat.{u} k} {p : A ⟶ B}
    (hp : IsHomologyBijective p) {d : ℕ}
    (hsub : ∀ n : ℤ, n < 0 ∨ (d : ℤ) < n → Subsingleton (A.homologyModule n))
    (hfree : ∀ n : ℤ, Module.Free A.homologyZero (A.homologyModule n) ∧
      Module.Finite A.homologyZero (A.homologyModule n))
    (e : Module.Basis (Fin d) A.homologyZero (A.homologyModule 1))
    (t : Module.Basis Unit A.homologyZero (A.homologyModule d)) (ht : t () = classProduct e) :
    (∀ n : ℤ, n < 0 ∨ (d : ℤ) < n → Subsingleton (B.homologyModule n)) ∧
      (∀ n : ℤ, Module.Free B.homologyZero (B.homologyModule n) ∧
        Module.Finite B.homologyZero (B.homologyModule n)) ∧
      ∃ e : Module.Basis (Fin d) B.homologyZero (B.homologyModule 1),
      ∃ t : Module.Basis Unit B.homologyZero (B.homologyModule d), t () = classProduct e := by
  have h₀ := hp.bijective_homologyZeroMap
  have hb := fun n => bijective_homologyModuleMap_of_isHomologyBijective hp n
  refine ⟨fun n hn => ?_, fun n => ?_, ?_⟩
  · have := hsub n hn
    exact (hb n).2.subsingleton
  · obtain ⟨_, _⟩ := hfree n
    obtain ⟨c, -⟩ := Module.Basis.exists_map_of_bijective h₀ (homologyModuleMap p n) (hb n)
      (Module.Free.chooseBasis A.homologyZero (A.homologyModule n))
    exact ⟨Module.Free.of_basis c, Module.Finite.of_basis c⟩
  · obtain ⟨e', he'⟩ := Module.Basis.exists_map_of_bijective h₀ (homologyModuleMap p 1) (hb 1) e
    obtain ⟨t', ht'⟩ := Module.Basis.exists_map_of_bijective h₀ (homologyModuleMap p d) (hb d) t
    refine ⟨e', t', ?_⟩
    rw [ht', ht, homologyModuleMap_classProduct]
    exact congrArg classProduct (funext fun i => (he' i).symm)

variable [Algebra ℚ k] {X Y : (semifreeAlgebras k).Obj}

/-- Maps whose edges have the same class agree on `H₀`. -/
theorem zeroHomologyMap_eq_of_homMk_eq {a b : X.1 ⟶ Y.1}
    (h : Truncated.HomotopyCategory.homMk (algebraEdge (R := X) (S := Y) a).toTruncated =
      Truncated.HomotopyCategory.homMk (algebraEdge (R := X) (S := Y) b).toTruncated) :
    zeroHomologyMap a = zeroHomologyMap b :=
  AlgHom.ext fun x => (zeroClassEquiv Y.1).injective <| by
    rw [zeroClassEquiv_zeroHomologyMap, zeroClassEquiv_zeroHomologyMap]
    exact Subtype.ext (congrArg Subtype.val (homologyModuleMap_eq_of_classOfHom_eq
      (p := a) (q := b) h.symm 0 ⟨(zeroClassEquiv X.1 x).1, (zeroClassEquiv X.1 x).2⟩) :)

/-- A triangle of the edges of maps commutes on `H₀`. -/
theorem zeroHomologyMap_comp_eq_of_compStruct {Z : (semifreeAlgebras k).Obj} {f : X.1 ⟶ Y.1}
    {g : Y.1 ⟶ Z.1} {h : X.1 ⟶ Z.1}
    (t : Edge.CompStruct (algebraEdge (R := X) (S := Y) f) (algebraEdge (R := Y) (S := Z) g)
      (algebraEdge (R := X) (S := Z) h)) :
    zeroHomologyMap (f ≫ g) = zeroHomologyMap h := by
  refine zeroHomologyMap_eq_of_homMk_eq ?_
  show classOfHom (homOfMap (f ≫ g)) = classOfHom (homOfMap h)
  rw [homOfMap_comp, ← classOfHom_comp]
  exact HomotopyCategory.homMk_comp_homMk t.toTruncated

/-- A map whose edge is left inverse to that of another is so on `H₀`. -/
theorem zeroHomologyMap_comp_of_compStruct {f : X.1 ⟶ Y.1} {g : Y.1 ⟶ X.1}
    (h : Nonempty (Edge.CompStruct (algebraEdge (R := X) (S := Y) f)
      (algebraEdge (R := Y) (S := X) g) (Edge.id _))) :
    zeroHomologyMap (f ≫ g) = AlgHom.id k _ := by
  obtain ⟨c⟩ := h
  refine (zeroHomologyMap_comp_eq_of_compStruct (h := 𝟙 X.1) ?_).trans zeroHomologyMap_id
  exact Edge.CompStruct.mk c.simplex c.d₂ c.d₀ (c.d₁.trans
    (congrArg (·.edge) ((edgeOfHom_id X).symm.trans (congrArg _ homOfMap_id.symm))))

omit [Algebra ℚ k] in
/-- A map that has a section on `H₀` is onto there. -/
theorem surjective_homologyZeroMap_of_section {A C : CommDGAlgCat.{u} k} {φ : A ⟶ C} {l : C ⟶ A}
    (hl : zeroHomologyMap (l ≫ φ) = AlgHom.id k _) : Function.Surjective (homologyZeroMap φ) :=
  fun x => by
    obtain ⟨x, rfl⟩ := (zeroClassEquiv C).surjective x
    refine ⟨zeroClassEquiv A (zeroHomologyMap l x), ?_⟩
    rw [← zeroClassEquiv_zeroHomologyMap, ← AlgHom.comp_apply, ← zeroHomologyMap_comp, hl]
    rfl

/-- The map from a factorisation of a map onto on `H₀` into the cobase change is bijective there
when the inclusion is. -/
theorem bijective_homologyZeroMap_pushHom {A C : CommDGAlgCat.{u} k} {φ : A ⟶ C}
    (E : CellExtension A) {q : E.total ⟶ C} (hq : E.incl ≫ q = φ) (hqb : IsHomologyBijective q)
    (hφ : Function.Surjective (homologyZeroMap φ))
    (h₀ : Function.Bijective (homologyZeroMap (E.push φ).incl)) :
    Function.Bijective (homologyZeroMap (E.pushHom φ)) := by
  have hq₀ := hqb.bijective_homologyZeroMap
  have hq' : (homologyZeroMap q).comp (homologyZeroMap E.incl) = homologyZeroMap φ := by
    rw [← homologyZeroMap_comp, hq]
  have hp : (homologyZeroMap (E.pushHom φ)).comp (homologyZeroMap E.incl) =
      (homologyZeroMap (E.push φ).incl).comp (homologyZeroMap φ) := by
    rw [← homologyZeroMap_comp, ← homologyZeroMap_comp, E.incl_pushHom]
  have : ⇑(homologyZeroMap (E.pushHom φ)) =
      homologyZeroMap (E.push φ).incl ∘ homologyZeroMap q := funext fun x => by
    obtain ⟨z, hz⟩ := hφ (homologyZeroMap q x)
    obtain rfl : homologyZeroMap E.incl z = x :=
      hq₀.1 ((RingHom.congr_fun hq' z).trans hz)
    exact (RingHom.congr_fun hp z).trans
      (congrArg (homologyZeroMap (E.push φ).incl) (RingHom.congr_fun hq' z).symm)
  rw [this]
  exact h₀.comp hq₀

namespace Prestack

/-- **The homology over the diagonal at a smooth affine open.** -/
theorem exists_diagonal_homology {k : Type u} [Field k] [CharZero k] {X Y : Prestack k} {f : X ⟶ Y}
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hY : InfinityCat.IsEquivalence Y.proj) (D : X ⟶ fibreProduct f f)
    (hD₁ : D ≫ fibreProduct.fst f f = 𝟙 X) (hD₂ : D ≫ fibreProduct.snd f f = 𝟙 X)
    (y : (dgPoints X : SSet.{u + 1}) _⦋0⦌) (hy : IsAffineOpenPoint X y.1.1)
    (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (hR : (dgPoints.algebra X).app _ y = algebraVertex R)
    (hd : ∀ q : ℤ, q ≠ 0 → homogeneousCycles R.1 q ≤ homogeneousBoundaries R.1 q)
    [Algebra.FiniteType k R.1.zeroHomology] {d : ℕ} (r : Fin d → R.1.zeroHomology)
    (b : Module.Basis (Fin d) R.1.zeroHomology Ω[R.1.zeroHomology⁄k])
    (hb : ∀ j, b j = KaehlerDifferential.D k R.1.zeroHomology (r j))
    (w : (Limits.pullback (dgPointsMap (pathReplacement.proj D))
      (altSlice.forget (SSet.const ((dgPointsMap D).app _ y) :
        Δ[0] ⟶ (dgPoints (fibreProduct f f) : SSet.{u + 1})))) _⦋0⦌)
    (hw : IsStronglyInitial w) :
    ∃ (P : {R : CommDGAlgCat.{u} k // IsSemifree R}) (g : R.1 ⟶ P.1),
      (dgPoints.algebra (fibreProduct f f)).app _ (slicePointEdge
        ((Limits.pullback.snd (dgPointsMap (pathReplacement.proj D))
          (altSlice.forget (SSet.const ((dgPointsMap D).app _ y) : Δ[0] ⟶ _))).app _ w)).edge =
            (algebraEdge g).edge ∧
      Function.Bijective (homologyZeroMap g) ∧
      (∀ n : ℤ, n < 0 ∨ (d : ℤ) < n → Subsingleton (P.1.homologyModule n)) ∧
      (∀ n : ℤ, Module.Free P.1.homologyZero (P.1.homologyModule n) ∧
        Module.Finite P.1.homologyZero (P.1.homologyModule n)) ∧
      ∃ e : Module.Basis (Fin d) P.1.homologyZero (P.1.homologyModule 1),
      ∃ t : Module.Basis Unit P.1.homologyZero (P.1.homologyModule d),
        t () = classProduct e := by
  obtain ⟨R', φ, hR', hl, hr, hw'⟩ := exists_multiplication_pushouts hT hY D hD₁ hD₂ y hy
  obtain rfl : R' = R :=
    congrArg (fun v : (DGAlgebra k) _⦋0⦌ => (show EnrichedFunctor SSet.{u}
      (SimplicialThickening (ULift.{u} (Fin 1))) (semifreeAlgebras k).Obj from v).obj ⟨⟨0⟩⟩)
      (hR'.symm.trans hR)
  obtain ⟨s, hs, hs₁, hs₂, hs₃⟩ := hw' w hw
  obtain ⟨E, q, hq, -, hqb, -⟩ := CellExtension.exists_semifree_factorization
    (B := tensorSemifree R' R') (C := R') φ
  have hl' := zeroHomologyMap_comp_of_compStruct hl
  have hr' := zeroHomologyMap_comp_of_compStruct hr
  obtain ⟨P, g, a, p, hg, ha, hp, hsq⟩ :=
    exists_pushCorner φ φ E q hq hqb s hs₁ hs₂ hs
  obtain ⟨h₀, hsub, hfree, e, t, ht⟩ :=
    exists_diagonal_homology_push R'.2 hd r b hb φ hl' hr' E q hq hqb
  have hp₀ := hp.bijective_homologyZeroMap
  have hpush : Function.Bijective (homologyZeroMap (E.pushHom φ)) :=
    bijective_homologyZeroMap_pushHom E hq hqb
    (surjective_homologyZeroMap_of_section hl') h₀
  have hg₀ : Function.Bijective (homologyZeroMap g) := by
    rw [homologyZeroMap_comp, homologyZeroMap_comp] at hsq
    refine (Function.Bijective.of_comp_iff _ ha.bijective_homologyZeroMap).1 ?_
    rw [show ⇑(homologyZeroMap g) ∘ homologyZeroMap a =
      homologyZeroMap p ∘ homologyZeroMap (E.pushHom φ) from congrArg DFunLike.coe hsq]
    exact hp₀.comp hpush
  exact ⟨P, g, hs₃.symm.trans hg, hg₀, hp.exterior_transfer hsub hfree e t ht⟩

end Prestack

end DerivedGeometry

end

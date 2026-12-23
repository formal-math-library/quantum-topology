import Canon.Lemmas.ClassicalLanglands.TorsorDesc.Invariant
import Canon.Lemmas.ClassicalLanglands.TorsorDesc.Product
import Mathlib.CategoryTheory.Products.Basic

/-!
# A map of product torsors is a pair of maps of torsors

The projection of a product torsor to one factor is covering, so a map of products that commutes
with the group of pairs comes from a unique pair of equivariant maps of the factors.

* `AlgebraicGeometry.SchemeTorsor.eq_of_proj_comp_eq`: two maps from the base that agree on a torsor
  are equal.
* `AlgebraicGeometry.SchemeTorsor.exists_hom_of_isPullback`: a map out of a fibre product that
  moves with the first factor is a map of that factor.
* `AlgebraicGeometry.SchemeTorsor.prodFunctor` is full and faithful.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {G G' : Over B} [GrpObj G] [GrpObj G'] {Y : Over B}

/-- Two maps out of the base that agree on the torsor are equal. -/
theorem eq_of_proj_comp_eq (P : SchemeTorsor G Y) {Z : Over B} {g h : Y ⟶ Z}
    (e : P.proj ≫ g = P.proj ≫ h) : g = h :=
  (P.existsUnique_desc (P.proj ≫ g)
    (by rw [← Category.assoc, P.act_proj, Category.assoc])).unique rfl e.symm

/-- Two points of a torsor over the same point of the base differ by an element of the group. -/
theorem exists_eq_act (P : SchemeTorsor G Y) {S : Over B} (x x' : S ⟶ P.tot)
    (e : x' ≫ P.proj = x ≫ P.proj) : ∃ g : S ⟶ G, x' = lift x g ≫ P.act := by
  refine ⟨P.isPullback.lift x' x e ≫ snd _ _, ?_⟩
  conv_lhs => rw [← P.isPullback.lift_fst x' x e]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;> simp

variable {P P' : SchemeTorsor G Y} {Q Q' : SchemeTorsor G' Y}

/-- A map out of the fibre product of `P` and `Q` that moves with the first factor factors
through an equivariant map out of `P`. -/
theorem exists_hom_of_isPullback {T : Over B} {a : T ⟶ P.tot} {b : T ⟶ Q.tot}
    (hab : IsPullback a b P.proj Q.proj) (f : T ⟶ P'.tot)
    (hproj : f ≫ P'.proj = a ≫ P.proj)
    (hact : ∀ {S : Over B} (x x' : S ⟶ T) (g : S ⟶ G),
      x' ≫ a = lift (x ≫ a) g ≫ P.act → x' ≫ f = lift (x ≫ f) g ≫ P'.act) :
    ∃ φ : P ⟶ P', a ≫ φ.hom = f := by
  let R := Q.pullback P.proj
  let x : R.tot ⟶ T := hab.lift R.proj (Q.pullbackFst P.proj) (Q.pullbackFst_proj P.proj).symm
  have inv : R.act ≫ x ≫ f = fst R.tot G' ≫ x ≫ f := by
    have := hact (fst R.tot G' ≫ x) (R.act ≫ x) 1 (by simp [x, R.act_proj, P.action.act_one_point])
    simpa [P'.action.act_one_point] using this
  obtain ⟨φ, hφ, -⟩ := R.existsUnique_desc (x ≫ f) inv
  have hf : a ≫ φ = f := by
    have e := (Q.isPullback_pullbackFst P.proj).lift b a hab.w.symm ≫= hφ
    rw [IsPullback.lift_snd_assoc, ← Category.assoc] at e
    rw [e]
    conv_rhs => rw [← Category.id_comp f]
    congr 1
    apply hab.hom_ext <;> simp [x, R]
  refine ⟨⟨φ, ?_, ?_⟩, hf⟩
  · refine R.eq_of_proj_comp_eq ?_
    rw [reassoc_of% hφ, hproj]
    simp [x]
  · let R' := Q.pullback (fst P.tot G ≫ P.proj)
    have w : (R'.proj ≫ fst P.tot G) ≫ P.proj =
        Q.pullbackFst (fst P.tot G ≫ P.proj) ≫ Q.proj := by
      rw [Q.pullbackFst_proj, Category.assoc]
    let z : R'.tot ⟶ T := hab.lift (R'.proj ≫ fst P.tot G) (Q.pullbackFst _) w
    let z' : R'.tot ⟶ T := hab.lift (R'.proj ≫ P.act) (Q.pullbackFst _)
      (by rw [Category.assoc, P.act_proj, ← Category.assoc]; exact w)
    refine R'.eq_of_proj_comp_eq ?_
    have := hact z z' (R'.proj ≫ snd P.tot G) (by simp [z, z', SchemeTorsor.act])
    rw [← hf] at this
    simpa [z, z', comp_lift_assoc] using this

instance : (prodFunctor G G' Y).Faithful where
  map_injective {P Q} φ ψ h := by
    have e : ((prodFunctor G G' Y).map φ).hom = ((prodFunctor G G' Y).map ψ).hom :=
      congrArg Hom.hom h
    have e₁ : P.1.prodFst P.2 ≫ φ.1.hom = P.1.prodFst P.2 ≫ ψ.1.hom := by
      simpa [prodFunctor] using congrArg (· ≫ Q.1.prodFst Q.2) e
    have e₂ : P.1.prodSnd P.2 ≫ φ.2.hom = P.1.prodSnd P.2 ≫ ψ.2.hom := by
      simpa [prodFunctor] using congrArg (· ≫ Q.1.prodSnd Q.2) e
    refine Prod.ext (Hom.ext ?_) (Hom.ext ?_)
    · refine (P.2.pullback P.1.proj).eq_of_proj_comp_eq ?_
      have := (P.1.isPullback_prodFst P.2).lift (P.2.pullback P.1.proj).proj
        (P.2.pullbackFst P.1.proj) (P.2.pullbackFst_proj _).symm ≫= e₁
      simpa using this
    · refine (P.1.pullback P.2.proj).eq_of_proj_comp_eq ?_
      have := (P.1.isPullback_prodFst P.2).lift (P.1.pullbackFst P.2.proj)
        (P.1.pullback P.2.proj).proj (P.1.pullbackFst_proj _) ≫= e₂
      simpa using this

instance : (prodFunctor G G' Y).Full where
  map_surjective {P Q} (F : P.1.prod P.2 ⟶ Q.1.prod Q.2) := by
    have hx : ∀ {S : Over B} (x x' : S ⟶ (P.1.prod P.2).tot) (g : S ⟶ G) (h : S ⟶ G'),
        x' ≫ P.1.prodFst P.2 = lift (x ≫ P.1.prodFst P.2) g ≫ P.1.act →
        x' ≫ P.1.prodSnd P.2 = lift (x ≫ P.1.prodSnd P.2) h ≫ P.2.act →
        x' ≫ F.hom = lift (x ≫ F.hom) (lift g h) ≫ (Q.1.prod Q.2).act := by
      intro S x x' g h h₁ h₂
      have e : x' = lift x (lift g h) ≫ (P.1.prod P.2).act := by
        apply (P.1.isPullback_prodFst P.2).hom_ext
        · simp [h₁, act_prodFst]
        · simp [h₂, act_prodSnd]
      rw [e, Category.assoc, F.act_hom, comp_lift_assoc]
      simp
    have hp : P.1.prodFst P.2 ≫ P.1.proj = (P.1.prod P.2).proj := rfl
    have hq : P.1.prodSnd P.2 ≫ P.2.proj = (P.1.prod P.2).proj :=
      ((P.1.isPullback_prodFst P.2).w).symm
    obtain ⟨φ, hφ⟩ := exists_hom_of_isPullback (P.1.isPullback_prodFst P.2)
      (F.hom ≫ Q.1.prodFst Q.2) (by rw [Category.assoc, hp, ← F.hom_proj]; rfl)
      (fun x x' g h => by
        obtain ⟨k, hk⟩ := P.2.exists_eq_act (x ≫ P.1.prodSnd P.2) (x' ≫ P.1.prodSnd P.2) (by
          simp only [Category.assoc, hq, ← hp]
          rw [reassoc_of% h, P.1.act_proj]
          simp)
        rw [reassoc_of% hx x x' g k h hk, act_prodFst, comp_lift_assoc]
        simp)
    obtain ⟨ψ, hψ⟩ := exists_hom_of_isPullback (P.1.isPullback_prodFst P.2).flip
      (F.hom ≫ Q.1.prodSnd Q.2)
      (by rw [Category.assoc, hq, ← F.hom_proj, ← (Q.1.isPullback_prodFst Q.2).w]; rfl)
      (fun x x' g h => by
        obtain ⟨k, hk⟩ := P.1.exists_eq_act (x ≫ P.1.prodFst P.2) (x' ≫ P.1.prodFst P.2) (by
          simp only [Category.assoc, hp, ← hq]
          rw [reassoc_of% h, P.2.act_proj]
          simp)
        rw [reassoc_of% hx x x' k g hk h, act_prodSnd, comp_lift_assoc]
        simp)
    exact ⟨(φ, ψ), Hom.ext ((Q.1.isPullback_prodFst Q.2).hom_ext
      (by simpa [prodFunctor] using hφ) (by simpa [prodFunctor] using hψ))⟩

end AlgebraicGeometry.SchemeTorsor

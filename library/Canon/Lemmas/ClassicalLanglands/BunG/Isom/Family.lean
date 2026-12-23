/-
Isomorphisms of two families of torsors on a two-chart curve are represented by an affine scheme.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Frames.BaseChange
import Canon.Lemmas.ClassicalLanglands.BunG.Isom.Generators
import Canon.Lemmas.ClassicalLanglands.BunG.Isom.Points

/-!
# The scheme of isomorphisms of two families

A pair of maps from two families over `R` into a family over `S` is the same as its map from the
first family and a pair of points of the algebras of isomorphisms on the charts whose values at
twisted generators differ by a power of the coordinate.  Such pairs of points are represented by an
affine scheme over `R`, which therefore represents the isomorphisms of the two families.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.exists_isom`: the universal pair of maps.
-/

noncomputable section

universe u

open TensorProduct
open HopfAlgebra (AffineTorsor)

namespace ClassicalLanglands.BunG.TwoChartTorsor

open ClassicalLanglands.Picard (TwoChartCurve)
open HopfAlgebra.AffineTorsor (isom isomMap pairing)

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
  {T T₂ : TwoChartTorsor H C R} {f : R →ₐ[k] S} {U : TwoChartTorsor H C S}

/-- A change of the parameters fixes the coordinate. -/
theorem map_coord (f : R →ₐ[k] S) :
    Algebra.TensorProduct.map f (AlgHom.id k C.A) (C.coord R : R ⊗[k] C.A) = C.coord S := by
  simp [TwoChartCurve.coord]

namespace Hom

/-- A pair of maps has points on the two charts, related on the overlap like the functions. -/
theorem exists_points (u : Hom f T U) (v : Hom f T₂ U) :
    ∃ (g₀ : isom T.P₀ T₂.P₀ →ₐ[k] S ⊗[k] C.A₀) (g₁ : isom T.P₁ T₂.P₁ →ₐ[k] S ⊗[k] C.A₁),
      (∀ b, algebraMap _ U.P₀.A (g₀ b) = pairing u.hom₀.toAlgHom v.hom₀.toAlgHom
        (u.hom₀.algebraMap_eq v.hom₀) b) ∧
      (∀ b, algebraMap _ U.P₁.A (g₁ b) = pairing u.hom₁.toAlgHom v.hom₁.toAlgHom
        (u.hom₁.algebraMap_eq v.hom₁) b) ∧
      ∀ (b₀ : isom T.P₀ T₂.P₀) (b₁ : isom T.P₁ T₂.P₁) (N : ℕ),
        isomMap T.ι₀ T₂.ι₀ b₀ = algebraMap (R ⊗[k] C.A) (isom T.P T₂.P)
          ((C.coord R : R ⊗[k] C.A) ^ N) * isomMap T.ι₁ T₂.ι₁ b₁ →
        C.res₀ S (g₀ b₀) = (C.coord S : S ⊗[k] C.A) ^ N * C.res₁ S (g₁ b₁) := by
  obtain ⟨g₀, h₀, -⟩ := AffineTorsor.existsUnique_point u.hom₀ v.hom₀
  obtain ⟨g₁, h₁, -⟩ := AffineTorsor.existsUnique_point u.hom₁ v.hom₁
  obtain ⟨g, h, -⟩ := AffineTorsor.existsUnique_point u.homOverlap v.homOverlap
  have e₀ := AffineTorsor.point_square T.ι₀ T₂.ι₀ U.ι₀ (f₀ := Algebra.TensorProduct.map f
    (AlgHom.id k C.A₀)) (fun x ↦ (map_res C.i₀ f x).symm) u.comm₀ v.comm₀ h₀ h
  have e₁ := AffineTorsor.point_square T.ι₁ T₂.ι₁ U.ι₁ (f₀ := Algebra.TensorProduct.map f
    (AlgHom.id k C.A₁)) (fun x ↦ (map_res C.i₁ f x).symm) u.comm₁ v.comm₁ h₁ h
  refine ⟨g₀, g₁, h₀, h₁, fun b₀ b₁ N hb ↦ ?_⟩
  calc C.res₀ S (g₀ b₀) = g (isomMap T.ι₀ T₂.ι₀ b₀) := (e₀ b₀).symm
    _ = g (algebraMap (R ⊗[k] C.A) (isom T.P T₂.P) ((C.coord R : R ⊗[k] C.A) ^ N)) *
          g (isomMap T.ι₁ T₂.ι₁ b₁) := by rw [hb, map_mul]
    _ = (C.coord S : S ⊗[k] C.A) ^ N * C.res₁ S (g₁ b₁) := by
      rw [AffineTorsor.point_algebraMap u.homOverlap v.homOverlap h, map_pow, map_coord, e₁]
      rfl

/-- Given one map, maps from the other family with the same points on the charts agree. -/
theorem eq_of_points_eq {u : Hom f T U} {v v' : Hom f T₂ U}
    (h₀ : ∀ b : isom T.P₀ T₂.P₀, pairing u.hom₀.toAlgHom v.hom₀.toAlgHom
        (u.hom₀.algebraMap_eq v.hom₀) b =
      pairing u.hom₀.toAlgHom v'.hom₀.toAlgHom (u.hom₀.algebraMap_eq v'.hom₀) b)
    (h₁ : ∀ b : isom T.P₁ T₂.P₁, pairing u.hom₁.toAlgHom v.hom₁.toAlgHom
        (u.hom₁.algebraMap_eq v.hom₁) b =
      pairing u.hom₁.toAlgHom v'.hom₁.toAlgHom (u.hom₁.algebraMap_eq v'.hom₁) b) : v = v' := by
  have e₀ : v.map₀ = v'.map₀ :=
    congrArg AffineTorsor.Hom.toAlgHom (AffineTorsor.Hom.eq_of_point_eq h₀)
  have e₁ : v.map₁ = v'.map₁ :=
    congrArg AffineTorsor.Hom.toAlgHom (AffineTorsor.Hom.eq_of_point_eq h₁)
  refine Hom.ext e₀ e₁ (congrArg AffineTorsor.Hom.toAlgHom
    (T₂.ι₀.extend_unique (e := v.homOverlap) (e' := v'.homOverlap) ?_))
  exact v.comm₀.trans ((congrArg U.ι₀.toAlgHom.comp e₀).trans v'.comm₀.symm)

/-- Given one map, points on the charts over the parameters that agree at twisted generators come
from a map from the other family. -/
theorem exists_of_points (u : Hom f T U) (g₀ : isom T.P₀ T₂.P₀ →ₐ[k] S ⊗[k] C.A₀)
    (g₁ : isom T.P₁ T₂.P₁ →ₐ[k] S ⊗[k] C.A₁)
    (hg₀ : ∀ b, g₀ (algebraMap _ (isom T.P₀ T₂.P₀) b) =
      Algebra.TensorProduct.map f (AlgHom.id k C.A₀) b)
    (hg₁ : ∀ b, g₁ (algebraMap _ (isom T.P₁ T₂.P₁) b) =
      Algebra.TensorProduct.map f (AlgHom.id k C.A₁) b)
    {r N : ℕ} (x₀ : Fin r → isom T.P₀ T₂.P₀) (x₁ : Fin r → isom T.P₁ T₂.P₁)
    (hx₁ : Algebra.adjoin (R ⊗[k] C.A₁) (Set.range x₁) = ⊤)
    (hx : ∀ l, isomMap T.ι₀ T₂.ι₀ (x₀ l) = algebraMap (R ⊗[k] C.A) (isom T.P T₂.P)
      ((C.coord R : R ⊗[k] C.A) ^ N) * isomMap T.ι₁ T₂.ι₁ (x₁ l))
    (hglue : ∀ l, C.res₀ S (g₀ (x₀ l)) =
      (C.coord S : S ⊗[k] C.A) ^ N * C.res₁ S (g₁ (x₁ l))) :
    ∃ v : Hom f T₂ U,
      (∀ b, algebraMap _ U.P₀.A (g₀ b) = pairing u.hom₀.toAlgHom v.hom₀.toAlgHom
        (u.hom₀.algebraMap_eq v.hom₀) b) ∧
      ∀ b, algebraMap _ U.P₁.A (g₁ b) = pairing u.hom₁.toAlgHom v.hom₁.toAlgHom
        (u.hom₁.algebraMap_eq v.hom₁) b := by
  obtain ⟨v₀, hv₀⟩ := AffineTorsor.exists_hom_of_point u.hom₀ g₀ hg₀
  obtain ⟨v₁, hv₁⟩ := AffineTorsor.exists_hom_of_point u.hom₁ g₁ hg₁
  let χ₀ := (Algebra.TensorProduct.map f (AlgHom.id k C.A)).comp ((C.res₀ R).restrictScalars k)
  let χ₁ := (Algebra.TensorProduct.map f (AlgHom.id k C.A)).comp ((C.res₁ R).restrictScalars k)
  obtain ⟨v, hv, -⟩ := T₂.ι₀.existsUnique_extend (χ' := χ₀)
    (χ := Algebra.TensorProduct.map f (AlgHom.id k C.A)) (fun _ ↦ rfl)
    (U.ι₀.comp v₀ (χ := χ₀) fun x ↦ map_res C.i₀ f x)
  obtain ⟨g, hg, -⟩ := AffineTorsor.existsUnique_point u.homOverlap v
  have e₀ := AffineTorsor.point_square T.ι₀ T₂.ι₀ U.ι₀ (f₀ := Algebra.TensorProduct.map f
    (AlgHom.id k C.A₀)) (fun x ↦ (map_res C.i₀ f x).symm) u.comm₀ hv hv₀ hg
  have hbase : ∀ b : R ⊗[k] C.A, g (algebraMap _ (isom T.P T₂.P) b) =
      Algebra.TensorProduct.map f (AlgHom.id k C.A) b :=
    AffineTorsor.point_algebraMap u.homOverlap v hg
  have key : ∀ b, g (isomMap T.ι₁ T₂.ι₁ b) = C.res₁ S (g₁ b) := fun b ↦ by
    have hb : b ∈ Algebra.adjoin (R ⊗[k] C.A₁) (Set.range x₁) := hx₁ ▸ Algebra.mem_top
    induction hb using Algebra.adjoin_induction with
    | mem x hx' =>
      obtain ⟨l, rfl⟩ := hx'
      have h := hglue l
      rw [← show g (isomMap T.ι₀ T₂.ι₀ (x₀ l)) = C.res₀ S (g₀ (x₀ l)) from e₀ (x₀ l), hx,
        map_mul, hbase, map_pow, map_coord] at h
      exact (Units.mul_right_inj (C.coord S ^ N)).1 (by simpa using h)
    | algebraMap c =>
      rw [AffineTorsor.isomMap_algebraMap, hbase, hg₁]
      exact map_res C.i₁ f c
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
    | mul x y _ _ hx hy => simp only [map_mul, hx, hy]
  have c₁ : U.ι₁.comp v₁ (χ := χ₁) (fun x ↦ map_res C.i₁ f x) =
      v.comp T₂.ι₁ (χ := χ₁) fun _ ↦ rfl := by
    refine AffineTorsor.Hom.eq_of_point_eq
      (h := u.homOverlap.comp T.ι₁ (χ := χ₁) fun _ ↦ rfl) fun b ↦ ?_
    rw [← AffineTorsor.point_comp hv₁ U.ι₁ (g := u.homOverlap.comp T.ι₁ (χ := χ₁) fun _ ↦ rfl)
        (g' := U.ι₁.comp v₁ (χ := χ₁) fun x ↦ map_res C.i₁ f x) u.comm₁ rfl b,
      ← AffineTorsor.point_isomMap T.ι₁ T₂.ι₁ hg
        (g := u.homOverlap.comp T.ι₁ (χ := χ₁) fun _ ↦ rfl)
        (g' := v.comp T₂.ι₁ (χ := χ₁) fun _ ↦ rfl) rfl rfl b]
    exact congrArg (algebraMap _ U.P.A) (key b).symm
  exact ⟨⟨v₀.toAlgHom, v₁.toAlgHom, v.toAlgHom, v₀.map_algebraMap, v₁.map_algebraMap,
    v.map_algebraMap, v₀.isEquivariant, v₁.isEquivariant, v.isEquivariant, hv,
    (congrArg AffineTorsor.Hom.toAlgHom c₁).symm⟩, hv₀, hv₁⟩

end Hom

variable [Algebra.FinitePresentation k H]

/-- **Isomorphisms of two families are represented by an affine scheme**: there are maps from both
into one family over an algebra `W` of finite type over the parameters through which every such
pair factors uniquely. -/
theorem exists_isom (T T₂ : TwoChartTorsor H C R) :
    ∃ (W : Type u) (_ : CommRing W) (_ : Algebra k W) (ι : R →ₐ[k] W) (U : TwoChartTorsor H C W)
      (u : Hom ι T U) (v : Hom ι T₂ U), ι.toRingHom.FiniteType ∧
      ∀ (S : Type u) [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (U' : TwoChartTorsor H C S)
        (u' : Hom f T U') (v' : Hom f T₂ U'),
        ∃! g : W →ₐ[k] S, g.comp ι = f ∧ ∃ w : Hom g U U',
          (w.map₀.comp u.map₀ = u'.map₀ ∧ w.map₁.comp u.map₁ = u'.map₁ ∧
            w.map.comp u.map = u'.map) ∧
          (w.map₀.comp v.map₀ = v'.map₀ ∧ w.map₁.comp v.map₁ = v'.map₁ ∧
            w.map.comp v.map = v'.map) := by
  obtain ⟨r, N, x₀, x₁, hx₀, hx₁, hx⟩ := exists_isomGenerators T T₂
  obtain ⟨W, _, _, ι, e₀, e₁, hι, he₀, he₁, hglue, huniv⟩ := exists_pointsAlgebra N x₀ hx₀ x₁ hx₁
  let E₀ : isom T.P₀ T₂.P₀ →ₐ[k] W ⊗[k] C.A₀ :=
    { e₀ with
      commutes' := fun c ↦ by
        show e₀ (algebraMap k (isom T.P₀ T₂.P₀) c) = _
        rw [IsScalarTower.algebraMap_apply k (R ⊗[k] C.A₀), he₀, AlgHom.commutes] }
  let E₁ : isom T.P₁ T₂.P₁ →ₐ[k] W ⊗[k] C.A₁ :=
    { e₁ with
      commutes' := fun c ↦ by
        show e₁ (algebraMap k (isom T.P₁ T₂.P₁) c) = _
        rw [IsScalarTower.algebraMap_apply k (R ⊗[k] C.A₁), he₁, AlgHom.commutes] }
  obtain ⟨U, ⟨u⟩⟩ := T.exists_hom ι
  obtain ⟨v, hv₀, hv₁⟩ := u.exists_of_points E₀ E₁ he₀ he₁ x₀ x₁ hx₁ hx hglue
  refine ⟨W, inferInstance, inferInstance, ι, U, u, v, hι, fun S _ _ f U' u' v' ↦ ?_⟩
  obtain ⟨g₀, g₁, hg₀, hg₁, hrel⟩ := u'.exists_points v'
  obtain ⟨g, ⟨hgι, hge₀, hge₁⟩, hguniq⟩ := huniv S f g₀ g₁
    (AffineTorsor.point_algebraMap u'.hom₀ v'.hom₀ hg₀)
    (AffineTorsor.point_algebraMap u'.hom₁ v'.hom₁ hg₁) fun l ↦ hrel _ _ N (hx l)
  obtain ⟨w, ⟨w₀, w₁, w₂⟩, -⟩ :=
    u.existsUnique_factor (χ := g) (χ' := f) (fun c ↦ (DFunLike.congr_fun hgι c).symm) u'
  have hcomp : ∀ (h : W →ₐ[k] S) (A₀ : Type u) [CommRing A₀] [Algebra k A₀] (b : R ⊗[k] A₀),
      h.comp ι = f → Algebra.TensorProduct.map f (AlgHom.id k A₀) b =
        Algebra.TensorProduct.map h (AlgHom.id k A₀)
          (Algebra.TensorProduct.map ι (AlgHom.id k A₀) b) := fun h A₀ _ _ b e ↦ by
    rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, e, AlgHom.comp_id]
  let v'' : Hom f T₂ U' :=
    { map₀ := w.map₀.comp v.map₀
      map₁ := w.map₁.comp v.map₁
      map := w.map.comp v.map
      map_algebraMap₀ := fun b ↦ by
        rw [AlgHom.comp_apply, v.map_algebraMap₀, w.map_algebraMap₀, hcomp g _ b hgι]
      map_algebraMap₁ := fun b ↦ by
        rw [AlgHom.comp_apply, v.map_algebraMap₁, w.map_algebraMap₁, hcomp g _ b hgι]
      map_algebraMap := fun b ↦ by
        rw [AlgHom.comp_apply, v.map_algebraMap, w.map_algebraMap, hcomp g _ b hgι]
      isEquivariant₀ := (w.comp v).isEquivariant₀
      isEquivariant₁ := (w.comp v).isEquivariant₁
      isEquivariant := (w.comp v).isEquivariant
      comm₀ := (w.comp v).comm₀
      comm₁ := (w.comp v).comm₁ }
  have hv'' : v'' = v' := by
    refine Hom.eq_of_points_eq (u := u') (fun b ↦ ?_) fun b ↦ ?_
    · rw [← AffineTorsor.point_comp hv₀ w.hom₀ (g := u'.hom₀) (g' := v''.hom₀) w₀.symm rfl b,
        ← hg₀]
      exact congrArg _ (hge₀ b)
    · rw [← AffineTorsor.point_comp hv₁ w.hom₁ (g := u'.hom₁) (g' := v''.hom₁) w₁.symm rfl b,
        ← hg₁]
      exact congrArg _ (hge₁ b)
  refine ⟨g, ⟨hgι, w, ⟨w₀, w₁, w₂⟩, congrArg Hom.map₀ hv'', congrArg Hom.map₁ hv'',
    congrArg Hom.map hv''⟩, fun g' ⟨hg'ι, w', ⟨a₀, a₁, _⟩, b₀, b₁, _⟩ ↦
      hguniq g' ⟨hg'ι, fun b ↦ ?_, fun b ↦ ?_⟩⟩
  · refine AffineTorsor.injective_algebraMap U'.P₀ ?_
    exact (AffineTorsor.point_comp hv₀ w'.hom₀ (g := u'.hom₀) (g' := v'.hom₀) a₀.symm
      b₀.symm b).trans (hg₀ b).symm
  · refine AffineTorsor.injective_algebraMap U'.P₁ ?_
    exact (AffineTorsor.point_comp hv₁ w'.hom₁ (g := u'.hom₁) (g' := v'.hom₁) a₁.symm
      b₁.symm b).trans (hg₁ b).symm

end ClassicalLanglands.BunG.TwoChartTorsor

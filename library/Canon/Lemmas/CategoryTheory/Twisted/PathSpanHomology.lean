/-
The homology of homotopy pullbacks of differential graded symmetric monoidal categories.
-/
import Canon.Lemmas.CategoryTheory.Twisted.HomotopyEquivalence
import Canon.Lemmas.CategoryTheory.Twisted.PathSpan

/-!
# The homology of homotopy pullbacks

The projection of a homotopy pullback of `F : A ⥤ C` and `G : B ⥤ C` to `A` is onto on morphisms,
and a quasi-isomorphism where `G` is one.

## Main results

* `CategoryTheory.PathSpan.exists_leftHom_eq`: the projection to `A` is onto on morphisms.
* `CategoryTheory.PathSpan.isHomologyIso_leftHom`, `CategoryTheory.PathSpan.isHomologyIso_rightHom`
* `CategoryTheory.PathSpan.exists_d_eq`: the two images of a cycle are homologous.
-/

universe w v u v₁ u₁ v₂ u₂

noncomputable section

namespace CategoryTheory

open ChainFactorization PolynomialPath

namespace PathForm

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- The path `t ↦ m + t m'` with the constant form `dt k`. -/
def segment (m m' k : M) : PathForm K M :=
  (PolynomialPath.const m + monomial 1 m', PolynomialPath.const k)

@[simp]
theorem value_segment (m m' k : M) (t : K) : value t (segment m m' k) = m + t • m' := by
  simp [value, segment]

@[simp]
theorem speed_segment (m m' k : M) (t : K) : speed t (segment m m' k) = k := by
  simp [speed, segment]

variable [CharZero K]

@[simp]
theorem slope_segment (m m' k : M) (t : K) : slope t (segment m m' k) = m' := by
  simp [slope, segment, derivative, operator_monomial]

/-- The path `t ↦ ∫₀ᵗ q` for a form `p + dt q`. -/
def primitive : PathForm K M →ₗ[K] PathForm K M :=
  LinearMap.inl K _ _ ∘ₗ integral ∘ₗ LinearMap.snd K _ _

variable (D : M →ₗ[K] M) {x : PathForm K M}

@[simp]
theorem value_zero_primitive (x : PathForm K M) : value 0 (primitive x) = 0 := integral_apply_zero _

@[simp]
theorem speed_primitive (x : PathForm K M) (t : K) : speed t (primitive x) = 0 := rfl

@[simp]
theorem slope_primitive (x : PathForm K M) (t : K) : slope t (primitive x) = speed t x :=
  congrArg (fun p : PolynomialPath K M => p.1 t) (derivative_integral x.2)

variable {D} in
/-- The path of a closed form differs from its start by the boundary of an integral. -/
theorem differential_value_primitive (hx : differential D x = 0) (t : K) :
    D (value t (primitive x)) = value t x - value 0 x := by
  have h : derivative x.1 = map D x.2 := sub_eq_zero.1 (Prod.ext_iff.1 hx).2
  have h' : map D (integral x.2) = x.1 - PolynomialPath.const (x.1.1 0) := by
    rw [← integral_map, ← h, integral_derivative]
  exact (congrArg (fun p : PolynomialPath K M => p.1 t) h').trans (by simp [value])

variable {D} in
theorem differential_segment (hD : ∀ m, D (D m) = 0) {m m' k : M} (hm : D m = 0) (hk : D k = m') :
    differential D (segment m m' k) = 0 :=
  PathForm.ext (fun t => by simp [hm, ← hk, hD]) fun t => by simp [hk]

variable {D} in
/-- A closed form that starts at a boundary is a boundary. -/
theorem differential_segment_add_primitive (hD : ∀ m, D (D m) = 0) (hx : differential D x = 0)
    {m : M} (hm : value 0 x = D m) (k : M) :
    differential D (segment m (D k) k + primitive x) = x :=
  PathForm.ext (fun t => by simp [hD, ← hm, differential_value_primitive hx]) fun t => by simp

end PathForm

open ChainDGCategory DGSymmetricMonoidalCategory LeftModule PathForm

namespace ObjectLift

variable {R : Type w} [CommRing R] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear R C] [ChainDGCategory R C] [DGSymmetricMonoidalCategory R C]
  {F : DGSymmetricMonoidalFunctor R A C} {X Y : C} (a : ObjectLift F X) (b : ObjectLift F Y)

/-- The morphism of `C` under a morphism of `A`. -/
def image : (a.obj ⟶ b.obj) →ₗ[R] (X ⟶ Y) :=
  have := b.isIso_hom
  Linear.leftComp R _ a.hom ∘ₗ Linear.rightComp R _ (inv b.hom) ∘ₗ restrictScalarsMonoidalMap F _ _

variable {a b}

theorem over_iff {f : X ⟶ Y} {x : a.obj ⟶ b.obj} : Over a b f x ↔ image a b x = f := by
  have := b.isIso_hom
  show f ≫ b.hom = a.hom ≫ F.map x ↔ a.hom ≫ F.map x ≫ inv b.hom = f
  rw [← Category.assoc, IsIso.comp_inv_eq, eq_comm]

theorem over_image (x : a.obj ⟶ b.obj) : Over a b (image a b x) x := over_iff.2 rfl

theorem image_d (x : a.obj ⟶ b.obj) : image a b (d _ _ x) = d X Y (image a b x) :=
  over_iff.1 (over_image x).d

theorem isHomologyIso_image (h : IsHomologyIso (d a.obj b.obj) (d (F.obj a.obj) (F.obj b.obj))
    (restrictScalarsMonoidalMap F a.obj b.obj)) :
    IsHomologyIso (d a.obj b.obj) (d X Y) (image a b) :=
  have := a.isIso_hom
  have := b.isIso_hom
  (h.comp (isHomologyIso_rightComp _ (homotopyEquivalences_of_isIso _
    (closedDegZero_inv _ b.hom_mem)))).comp
      (isHomologyIso_leftComp (homotopyEquivalences_of_isIso _ a.hom_mem) _)

end ObjectLift

namespace PathSpan

variable {K : Type w} [Field K] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear K A]
  [ChainDGCategory K A] [DGSymmetricMonoidalCategory K A] {B : Type u₂} [Category.{v₂} B]
  [Preadditive B] [Linear K B] [ChainDGCategory K B] [DGSymmetricMonoidalCategory K B] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear K C] [ChainDGCategory K C]
  [DGSymmetricMonoidalCategory K C] {F : DGSymmetricMonoidalFunctor K A C}
  {G : DGSymmetricMonoidalFunctor K B C} {P Q : PathSpan F G}

open ObjectLift (image)

theorem value_zero (f : P ⟶ Q) :
    value 0 (midHom P Q f) = image P.left Q.left (leftHom P Q f) :=
  (ObjectLift.over_iff.1 (over_left f)).symm

theorem value_one (f : P ⟶ Q) :
    value 1 (midHom P Q f) = image P.right Q.right (rightHom P Q f) :=
  (ObjectLift.over_iff.1 (over_right f)).symm

/-- The segment between the images of two morphisms. -/
def segmentHom (x : P.left.obj ⟶ Q.left.obj) (y : P.right.obj ⟶ Q.right.obj)
    (k : P.mid.obj ⟶ Q.mid.obj) : P ⟶ Q :=
  mk' (segment (image P.left Q.left x) (image P.right Q.right y - image P.left Q.left x) k) x y
    (ObjectLift.over_iff.2 (by simp)) (ObjectLift.over_iff.2 (by simp))

theorem exists_leftHom_eq (x : P.left.obj ⟶ Q.left.obj) : ∃ f, leftHom P Q f = x :=
  ⟨segmentHom x 0 0, rfl⟩

variable [CharZero K]

theorem d_segmentHom {x : P.left.obj ⟶ Q.left.obj} {y : P.right.obj ⟶ Q.right.obj}
    {k : P.mid.obj ⟶ Q.mid.obj} (hx : d _ _ x = 0) (hy : d _ _ y = 0)
    (hk : d _ _ k = image P.right Q.right y - image P.left Q.left x) :
    d P Q (segmentHom x y k) = 0 :=
  hom_ext (differential_segment (fun _ => d_d _) (by rw [← ObjectLift.image_d, hx, map_zero]) hk)
    hx hy

/-- The two images of a cycle are homologous. -/
theorem exists_d_eq {f : P ⟶ Q} (hf : d P Q f = 0) : ∃ k,
    d P.mid.obj Q.mid.obj k = image P.right Q.right (rightHom P Q f) -
      image P.left Q.left (leftHom P Q f) :=
  ⟨value 1 (primitive (midHom P Q f)), by
    rw [← value_zero, ← value_one]
    exact differential_value_primitive (congrArg (midHom P Q) hf) 1⟩

theorem exists_d_eq_of_ofIso {a a' : A} {b b' : B} {e : F.obj a ≅ G.obj b}
    {e' : F.obj a' ≅ G.obj b'} {he : closedDegZero C e.hom} {he' : closedDegZero C e'.hom}
    {f : ofIso e he ⟶ ofIso e' he'} (hf : d _ _ f = 0) : ∃ k : F.obj a ⟶ F.obj a',
      d _ _ k = e.hom ≫ G.map (X := b) (Y := b') (rightHom _ _ f) ≫ e'.inv -
        F.map (X := a) (Y := a') (leftHom _ _ f) := by
  obtain ⟨k, hk⟩ := exists_d_eq hf
  refine ⟨k, hk.trans (congrArg₂ (· - ·) (ObjectLift.over_iff.1 ?_) (ObjectLift.over_iff.1 ?_))⟩
  · show (e.hom ≫ G.map _ ≫ e'.inv) ≫ e'.hom = e.hom ≫ G.map _
    rw [Category.assoc, Category.assoc, e'.inv_hom_id, Category.comp_id]
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Where `G` is a quasi-isomorphism, so is the projection to `A`. -/
theorem isHomologyIso_leftHom (hG : IsHomologyIso (d P.right.obj Q.right.obj) (d _ _)
    (restrictScalarsMonoidalMap G P.right.obj Q.right.obj)) :
    IsHomologyIso (d P Q) (d P.left.obj Q.left.obj) (leftHom P Q) := by
  have hG := ObjectLift.isHomologyIso_image (a := P.right) (b := Q.right) hG
  refine ⟨rfl, fun f hf => ?_, fun x hx => ?_⟩
  · rintro ⟨x, hx⟩
    let γ := midHom P Q f
    have hγ (t : K) : d _ _ (value t (primitive γ)) = value t γ - value 0 γ :=
      differential_value_primitive (congrArg (midHom P Q) hf) t
    have h₀ : value 0 γ = d _ _ (image P.left Q.left x) := by
      rw [value_zero, ← hx, ObjectLift.image_d]
    have h₁ : value 1 γ = image P.right Q.right (rightHom P Q f) := value_one f
    obtain ⟨y, hy⟩ := hG.2.1 (rightHom P Q f) (congrArg (rightHom P Q) hf)
      ⟨value 1 (primitive γ) + image P.left Q.left x, by rw [map_add, hγ, ← h₀, sub_add_cancel, h₁]⟩
    obtain ⟨y', hy', k, hk⟩ := hG.2.2
      (image P.right Q.right y - image P.left Q.left x - value 1 (primitive γ)) (by
        rw [map_sub, map_sub, hγ, ← ObjectLift.image_d, hy, ← h₀, h₁]
        abel)
    let δ : PathForm K (P.mid.obj ⟶ Q.mid.obj) :=
      segment (image P.left Q.left x) (d _ _ k) k + primitive γ
    have hδ : value 0 δ = image P.left Q.left x := by simp [δ]
    have hδ' : value 1 δ = image P.right Q.right (y - y') := by
      rw [map_add, value_segment, hk, map_sub, one_smul]
      abel
    refine ⟨mk' δ x (y - y') (ObjectLift.over_iff.2 hδ.symm) (ObjectLift.over_iff.2 hδ'.symm),
      hom_ext (differential_segment_add_primitive (fun _ => d_d _) (congrArg (midHom P Q) hf) h₀ k)
        hx (show d _ _ (y - y') = _ by rw [map_sub, hy, hy', sub_zero])⟩
  · obtain ⟨y, hy, k, hk⟩ := hG.2.2 (image P.left Q.left x) (by
      rw [← ObjectLift.image_d, hx, map_zero])
    exact ⟨segmentHom x y (-k), d_segmentHom hx hy (by rw [map_neg, hk, neg_sub]), 0,
      (map_zero _).trans (sub_self x).symm⟩

/-- Where `F` and `G` are quasi-isomorphisms, so is the projection to `B`. -/
theorem isHomologyIso_rightHom (hF : IsHomologyIso (d P.left.obj Q.left.obj) (d _ _)
    (restrictScalarsMonoidalMap F P.left.obj Q.left.obj))
    (hG : IsHomologyIso (d P.right.obj Q.right.obj) (d _ _)
      (restrictScalarsMonoidalMap G P.right.obj Q.right.obj)) :
    IsHomologyIso (d P Q) (d P.right.obj Q.right.obj) (rightHom P Q) := by
  have hF := ObjectLift.isHomologyIso_image (a := P.left) (b := Q.left) hF
  refine ⟨rfl, fun f hf => ?_, fun y hy => ?_⟩
  · rintro ⟨y, hy⟩
    obtain ⟨k, hk⟩ := exists_d_eq hf
    exact (isHomologyIso_leftHom hG).2.1 f hf (hF.2.1 _ (congrArg (leftHom P Q) hf)
      ⟨image P.right Q.right y - k, by rw [map_sub, hk, ← ObjectLift.image_d, hy, sub_sub_cancel]⟩)
  · obtain ⟨x, hx, k, hk⟩ := hF.2.2 (image P.right Q.right y) (by
      rw [← ObjectLift.image_d, hy, map_zero])
    exact ⟨segmentHom x y k, d_segmentHom hx hy hk, 0, (map_zero _).trans (sub_self y).symm⟩

end PathSpan

end CategoryTheory

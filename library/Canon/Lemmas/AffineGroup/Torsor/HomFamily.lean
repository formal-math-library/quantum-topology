import Canon.Lemmas.AffineGroup.Torsor.Effective
import Canon.Lemmas.AffineGroup.Torsor.Trivial

/-!
# Torsors induced along families of homomorphisms

A family over `Spec D` of homomorphisms from `Spec H'` to `Spec H` induces from every torsor under
`Spec H'` over `Spec D` one under `Spec H`: the trivial torsor over the given torsor descends.

## Main definitions and results

* `HopfAlgebra.HomFamily`: families of homomorphisms, on points.
* `HopfAlgebra.AffineTorsor.HomOver`: maps of torsors along them.
* `HopfAlgebra.AffineTorsor.exists_homOver`: the induced torsor.
-/

noncomputable section

universe u

open TensorProduct WithConv RightComodule

namespace RightComodule.IsAlgebraCoaction

variable {k H A B T : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing A]
  [Algebra k A] [CommRing B] [Algebra k B] [CommRing T] [Algebra k T] {P : RightComodule k H A}
  {Q : RightComodule k H B}

/-- Maps that commute with the action of all points are equivariant. -/
theorem isEquivariant_of_act (hP : P.IsAlgebraCoaction) (hQ : Q.IsAlgebraCoaction) {f : A →ₐ[k] B}
    (h : (hQ.act (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] H)
      (toConv Algebra.TensorProduct.includeRight)).comp f =
        hP.act (Algebra.TensorProduct.includeLeft.comp f)
          (toConv Algebra.TensorProduct.includeRight)) :
    P.IsEquivariant Q f.toLinearMap := by
  refine LinearMap.ext fun a => ?_
  have h' := DFunLike.congr_fun h a
  rw [← hQ.algHom_eq_act, act_apply] at h'
  refine Eq.trans ?_ h'.symm
  change f.toLinearMap.rTensor H (P.coact a) = _
  induction P.coact a using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul b c => simp

/-- Points of a fibred product are moved on both sides. -/
theorem act_relTensor {R : Type u} [CommRing R] [Algebra R A] [Algebra R B] [Algebra k R]
    [IsScalarTower k R A] [IsScalarTower k R B] (hP : P.IsAlgebraCoaction)
    (hPR : P.IsInvariantOver R) (hQ : Q.IsAlgebraCoaction) (hQR : Q.IsInvariantOver R)
    (y : A ⊗[R] B →ₐ[k] T) (g : WithConv (H →ₐ[k] T)) :
    ((hP.isAlgebraCoaction_relTensor hPR hQ hQR).act y g).comp
        ((Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B).restrictScalars k) =
      hP.act (y.comp ((Algebra.TensorProduct.includeLeft :
        A →ₐ[R] A ⊗[R] B).restrictScalars k)) g ∧
    ((hP.isAlgebraCoaction_relTensor hPR hQ hQR).act y g).comp
        ((Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B).restrictScalars k) =
      hQ.act (y.comp ((Algebra.TensorProduct.includeRight :
        B →ₐ[R] A ⊗[R] B).restrictScalars k)) g :=
  ⟨hP.act_comp_of_isEquivariant _ (hP.isEquivariant_relIncludeLeft hPR hQ hQR) y g,
    hQ.act_comp_of_isEquivariant _ (hP.isEquivariant_relIncludeRight hPR hQ hQR) y g⟩

/-- The trivial coaction moves no point. -/
theorem act_trivialAlgebra (x : A →ₐ[k] T) (g : WithConv (H →ₐ[k] T)) :
    (isAlgebraCoaction_trivialAlgebra (k := k) (H := H) (A := A)).act x g = x :=
  AlgHom.ext fun _ => act_apply_of_mem_invariants _ x g (mem_invariants.2 rfl)

/-- Points of the regular coaction are moved by multiplication. -/
theorem act_self (h : (RightComodule.self k H).IsAlgebraCoaction) (x : H →ₐ[k] T)
    (g : WithConv (H →ₐ[k] T)) : h.act x g = (toConv x * g).ofConv := by
  refine AlgHom.ext fun a => ?_
  rw [act_apply, AlgHom.convMul_apply]
  rfl

end RightComodule.IsAlgebraCoaction

namespace HopfAlgebra

variable (k H' H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H']

/-- A family over `Spec D` of homomorphisms from the group `Spec H'` to the group `Spec H`, on
points. -/
structure HomFamily (D : Type u) [CommRing D] [Algebra k D] where
  /-- The homomorphism at a point of the base. -/
  hom : ∀ {T : Type u} [CommRing T] [Algebra k T], (D →ₐ[k] T) → Points k H' T →* Points k H T
  pointsMap_hom : ∀ {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T']
    (f : T →ₐ[k] T') (δ : D →ₐ[k] T) (g : Points k H' T),
    pointsMap k H f (hom δ g) = hom (f.comp δ) (pointsMap k H' f g)

variable {k H' H} {D D' D₀ : Type u} [CommRing D] [Algebra k D] [CommRing D'] [Algebra k D']
  [CommRing D₀] [Algebra k D₀]

/-- The restriction of a family to another base. -/
def HomFamily.restrict (χ : HomFamily k H' H D) (f : D →ₐ[k] D') : HomFamily k H' H D' where
  hom δ := χ.hom (δ.comp f)
  pointsMap_hom g δ p := χ.pointsMap_hom g (δ.comp f) p

/-- Two points of a group with the same map of functions agree. -/
theorem Points.ext_ofConv {T : Type u} [CommRing T] [Algebra k T] {g g' : Points k H T}
    (h : (g : WithConv (H →ₐ[k] T)).ofConv = (g' : WithConv (H →ₐ[k] T)).ofConv) : g = g' :=
  Units.ext (WithConv.ofConv_injective h)

namespace AffineTorsor

/-- A map from a torsor under `Spec H'` over `Spec D` to a torsor under `Spec H` over `Spec D₀`
along a family of homomorphisms, on functions. -/
structure HomOver (χ : HomFamily k H' H D) (ψ : D₀ →ₐ[k] D) (U : AffineTorsor k H D₀)
    (Q : AffineTorsor k H' D) where
  /-- The map of functions. -/
  toAlgHom : U.A →ₐ[k] Q.A
  act_comp : ∀ {T : Type u} [CommRing T] [Algebra k T] (x : Q.A →ₐ[k] T) (g : Points k H' T),
    (Q.isAlgebraCoaction.act x g).comp toAlgHom =
      U.isAlgebraCoaction.act (x.comp toAlgHom) (χ.hom (x.comp Q.baseMap) g : Points k H T)
  map_algebraMap : ∀ b, toAlgHom (algebraMap D₀ U.A b) = algebraMap D Q.A (ψ b)

/-- Two points of a torsor over one point of the base differ by one element of the group. -/
theorem existsUnique_act_eq (Q : AffineTorsor k H' D) {T : Type u} [CommRing T] [Algebra k T]
    (x y : Q.A →ₐ[k] T) (h : x.comp Q.baseMap = y.comp Q.baseMap) :
    ∃! g : Points k H' T, Q.isAlgebraCoaction.act x g = y := by
  obtain ⟨g, hg, hu⟩ := Q.isTorsor.existsUnique_act_eq x y fun r => DFunLike.congr_fun h r
  refine ⟨Points.ofAlgHom k H' g.ofConv, hg, fun g' hg' => Units.ext (hu g' hg')⟩

section Induced

variable (χ : HomFamily k H' H D) (Q : AffineTorsor k H' D)

/-- The first point of a pair of points of a torsor and of the trivial torsor over it. -/
abbrev pairFst : Q.A →ₐ[k] Q.A ⊗[D] (Q.A ⊗[k] H) :=
  (Algebra.TensorProduct.includeLeft (S := D)).restrictScalars k

/-- The second point of such a pair. -/
abbrev pairSnd : Q.A ⊗[k] H →ₐ[k] Q.A ⊗[D] (Q.A ⊗[k] H) :=
  (Algebra.TensorProduct.includeRight (R := D) (A := Q.A)).restrictScalars k

/-- The two points of a pair lie over one point of the base. -/
theorem pairFst_comp_baseMap : (pairFst (H := H) Q).comp Q.baseMap =
    ((pairSnd Q).comp Algebra.TensorProduct.includeLeft).comp Q.baseMap := AlgHom.ext fun b => by
  change (algebraMap D Q.A b) ⊗ₜ[D] (1 : Q.A ⊗[k] H) = 1 ⊗ₜ[D] (algebraMap D Q.A b ⊗ₜ[k] (1 : H))
  rw [Algebra.algebraMap_eq_smul_one, smul_tmul]
  rfl

/-- Points of the trivial torsor over a torsor. -/
theorem tensorPoint_ext {T : Type u} [CommRing T] [Algebra k T] {f f' : Q.A ⊗[k] H →ₐ[k] T}
    (h : f.comp Algebra.TensorProduct.includeLeft = f'.comp Algebra.TensorProduct.includeLeft)
    (h' : Points.ofAlgHom k H (f.comp Algebra.TensorProduct.includeRight) =
      Points.ofAlgHom k H (f'.comp Algebra.TensorProduct.includeRight)) : f = f' := by
  have h'' := congrArg (fun u : Points k H T => (u : WithConv (H →ₐ[k] T)).ofConv) h'
  exact Algebra.TensorProduct.ext h h''

/-- Two points over one point of the base are a pair. -/
theorem exists_pairPoint {T : Type u} [CommRing T] [Algebra k T] (x : Q.A →ₐ[k] T)
    (y : Q.A ⊗[k] H →ₐ[k] T)
    (h : ∀ b, x (algebraMap D Q.A b) = y (algebraMap D Q.A b ⊗ₜ 1)) :
    ∃ w : Q.A ⊗[D] (Q.A ⊗[k] H) →ₐ[k] T, w.comp (pairFst Q) = x ∧ w.comp (pairSnd Q) = y := by
  let _ : Algebra D T := (x.comp Q.baseMap).toRingHom.toAlgebra
  have : IsScalarTower k D T := .of_algebraMap_eq fun c => ((x.comp Q.baseMap).commutes c).symm
  let x' : Q.A →ₐ[D] T := { x.toRingHom with commutes' := fun _ => rfl }
  let y' : Q.A ⊗[k] H →ₐ[D] T := { y.toRingHom with commutes' := fun b => (h b).symm }
  exact ⟨(Algebra.TensorProduct.lift x' y' fun _ _ => Commute.all _ _).restrictScalars k,
    AlgHom.ext fun a => by simp [x'], AlgHom.ext fun a => by simp [y']⟩

/-- The map that moves the second point of a pair to the fibre over the first. -/
theorem exists_pairMap : ∃ θ : Q.A ⊗[k] H →ₐ[k] Q.A ⊗[D] (Q.A ⊗[k] H),
    θ.comp Algebra.TensorProduct.includeLeft = pairFst Q ∧
      ∀ {T : Type u} [CommRing T] [Algebra k T] (w : Q.A ⊗[D] (Q.A ⊗[k] H) →ₐ[k] T)
        (g : Points k H' T), Q.isAlgebraCoaction.act (w.comp (pairFst Q)) g =
          w.comp ((pairSnd Q).comp Algebra.TensorProduct.includeLeft) →
        Points.ofAlgHom k H ((w.comp θ).comp Algebra.TensorProduct.includeRight) =
          χ.hom ((w.comp (pairFst Q)).comp Q.baseMap) g *
            Points.ofAlgHom k H (w.comp ((pairSnd Q).comp Algebra.TensorProduct.includeRight)) := by
  obtain ⟨g, hg, -⟩ := Q.existsUnique_act_eq _ _ (pairFst_comp_baseMap (H := H) Q)
  let c := χ.hom ((pairFst Q).comp Q.baseMap) g *
    Points.ofAlgHom k H ((pairSnd Q).comp Algebra.TensorProduct.includeRight)
  let θ : Q.A ⊗[k] H →ₐ[k] Q.A ⊗[D] (Q.A ⊗[k] H) :=
    Algebra.TensorProduct.lift (pairFst Q) (c : WithConv (H →ₐ[k] _)).ofConv
      fun _ _ => Commute.all _ _
  have hθr : Points.ofAlgHom k H (θ.comp Algebra.TensorProduct.includeRight) = c :=
    Points.ext_ofConv (AlgHom.ext fun a => by simp [θ])
  refine ⟨θ, AlgHom.ext fun a => by simp [θ], fun {T} _ _ w g' hg' => ?_⟩
  have e : pointsMap k H' w g = g' := by
    refine (Q.existsUnique_act_eq (w.comp (pairFst Q)) _ ?_).unique ?_ hg'
    · rw [AlgHom.comp_assoc, AlgHom.comp_assoc, pairFst_comp_baseMap]
    · rw [← hg]
      exact (Q.isAlgebraCoaction.comp_act w (pairFst Q) g).symm
  refine (congrArg (pointsMap k H w) hθr).trans ?_
  rw [map_mul, χ.pointsMap_hom, e]
  rfl

variable {χ Q} {θ : Q.A ⊗[k] H →ₐ[k] Q.A ⊗[D] (Q.A ⊗[k] H)}
  (hθ : θ.comp Algebra.TensorProduct.includeLeft = pairFst Q)
  (hw : ∀ {T : Type u} [CommRing T] [Algebra k T] (w : Q.A ⊗[D] (Q.A ⊗[k] H) →ₐ[k] T)
    (g : Points k H' T), Q.isAlgebraCoaction.act (w.comp (pairFst Q)) g =
      w.comp ((pairSnd Q).comp Algebra.TensorProduct.includeLeft) →
    Points.ofAlgHom k H ((w.comp θ).comp Algebra.TensorProduct.includeRight) =
      χ.hom ((w.comp (pairFst Q)).comp Q.baseMap) g *
        Points.ofAlgHom k H (w.comp ((pairSnd Q).comp Algebra.TensorProduct.includeRight)))
include hθ hw

/-- Moving a point through three fibres. -/
theorem comp_pairMap_eq {T : Type u} [CommRing T] [Algebra k T]
    (i w w' : Q.A ⊗[D] (Q.A ⊗[k] H) →ₐ[k] T) (hX : w.comp (pairFst Q) = w'.comp (pairFst Q))
    (hj : w.comp (pairSnd Q) = i.comp θ) (hj' : w'.comp (pairSnd Q) = i.comp (pairSnd Q)) :
    w.comp θ = w'.comp θ := by
  obtain ⟨g, hg, -⟩ := Q.existsUnique_act_eq _ _ (pairFst_comp_baseMap (H := H) Q)
  have hb : (w'.comp (pairFst Q)).comp Q.baseMap = (i.comp (pairFst Q)).comp Q.baseMap := by
    rw [← hX, AlgHom.comp_assoc, pairFst_comp_baseMap, ← AlgHom.comp_assoc, ← AlgHom.comp_assoc,
      hj, AlgHom.comp_assoc i, hθ]
  obtain ⟨g₁, hg₁, -⟩ := Q.existsUnique_act_eq (w'.comp (pairFst Q)) (i.comp (pairFst Q)) hb
  have hg' : Q.isAlgebraCoaction.act (i.comp (pairFst Q)) (pointsMap k H' i g) =
      i.comp ((pairSnd Q).comp Algebra.TensorProduct.includeLeft) := by
    rw [← hg]
    exact (Q.isAlgebraCoaction.comp_act i (pairFst Q) g).symm
  have e₁ : Points.ofAlgHom k H (w.comp ((pairSnd Q).comp Algebra.TensorProduct.includeRight)) =
      χ.hom ((i.comp (pairFst Q)).comp Q.baseMap) (pointsMap k H' i g) *
        Points.ofAlgHom k H (i.comp ((pairSnd Q).comp Algebra.TensorProduct.includeRight)) := by
    rw [← AlgHom.comp_assoc, hj]
    exact hw i _ hg'
  have e₂ : w'.comp ((pairSnd Q).comp Algebra.TensorProduct.includeRight) =
      i.comp ((pairSnd Q).comp Algebra.TensorProduct.includeRight) := by
    rw [← AlgHom.comp_assoc, hj', AlgHom.comp_assoc]
  refine tensorPoint_ext Q ?_ ?_
  · rw [AlgHom.comp_assoc, AlgHom.comp_assoc, hθ, hX]
  · rw [hw w g₁ (by rw [hX, hg₁, ← AlgHom.comp_assoc, hj, AlgHom.comp_assoc, hθ]),
      hw w' (g₁ * pointsMap k H' i g) (by
        rw [Units.val_mul, ← IsAlgebraCoaction.act_act, hg₁, hg', ← AlgHom.comp_assoc,
          ← AlgHom.comp_assoc, hj']),
      hX, map_mul, mul_assoc, e₁, e₂, hb]

/-- The map between the fibres of the trivial torsor is a descent datum. -/
theorem isDescentDatum_pairMap (θ' : Q.A ⊗[k] H →ₐ[Q.A] Q.A ⊗[D] (Q.A ⊗[k] H))
    (hθ' : ∀ a, θ' a = θ a) : Algebra.IsDescentDatum θ' := by
  constructor
  · intro a
    let w : Q.A ⊗[D] (Q.A ⊗[k] H) →ₐ[k] Q.A ⊗[k] H :=
      (Algebra.TensorProduct.lift (Algebra.ofId Q.A (Q.A ⊗[k] H)) (AlgHom.id D _)
        fun _ _ => Commute.all _ _).restrictScalars k
    have h₁ : w.comp (pairFst Q) = Algebra.TensorProduct.includeLeft :=
      AlgHom.ext fun a => by simp [w, Algebra.ofId_apply]
    have h₂ : w.comp (pairSnd Q) = AlgHom.id k _ := AlgHom.ext fun a => by
      simp [w, ← Algebra.TensorProduct.one_def]
    rw [hθ']
    refine DFunLike.congr_fun (tensorPoint_ext Q (f := w.comp θ) (f' := AlgHom.id k _) ?_ ?_) a
    · rw [AlgHom.comp_assoc, hθ, h₁, AlgHom.id_comp]
    · rw [hw w 1 (by
        rw [Units.val_one, IsAlgebraCoaction.act_one, h₁, ← AlgHom.comp_assoc, h₂]
        rfl), map_one, one_mul, ← AlgHom.comp_assoc, h₂]
  · intro a
    rw [hθ']
    refine DFunLike.congr_fun (comp_pairMap_eq hθ hw (T := Q.A ⊗[D] (Q.A ⊗[D] (Q.A ⊗[k] H)))
      ((Algebra.TensorProduct.includeRight (R := D) (A := Q.A)).restrictScalars k)
      ((Algebra.TensorProduct.map (AlgHom.id D Q.A) (θ'.restrictScalars D)).restrictScalars k)
      ((Algebra.TensorProduct.map (AlgHom.id D Q.A) (Algebra.TensorProduct.includeRight :
        Q.A ⊗[k] H →ₐ[D] Q.A ⊗[D] (Q.A ⊗[k] H))).restrictScalars k)
      (AlgHom.ext fun a => ?_) (AlgHom.ext fun a => ?_) (AlgHom.ext fun a => ?_)) a
    · simp [← Algebra.TensorProduct.one_def]
    · simp [hθ']
    · simp

omit hθ hw in
/-- The coaction on the trivial torsor over a torsor. -/
theorem act_tensorPoint {P : RightComodule k H (Q.A ⊗[k] H)}
    (hPe : P = (isAlgebraCoaction_trivialAlgebra (k := k) (H := H) (A := Q.A)).relTensor (R := k)
      (fun _ => rfl) (isAlgebraCoaction_regular k H) (isTorsor_regular k H).isInvariantOver)
    (hP : P.IsAlgebraCoaction) {T : Type u} [CommRing T] [Algebra k T]
    (y : Q.A ⊗[k] H →ₐ[k] T) (u : Points k H T) :
    (hP.act y u).comp Algebra.TensorProduct.includeLeft =
        y.comp Algebra.TensorProduct.includeLeft ∧
      Points.ofAlgHom k H ((hP.act y u).comp Algebra.TensorProduct.includeRight) =
        Points.ofAlgHom k H (y.comp Algebra.TensorProduct.includeRight) * u := by
  subst hPe
  obtain ⟨h₁, h₂⟩ := IsAlgebraCoaction.act_relTensor (R := k)
    (isAlgebraCoaction_trivialAlgebra (k := k) (H := H) (A := Q.A)) (fun _ => rfl)
    (isAlgebraCoaction_regular k H) (isTorsor_regular k H).isInvariantOver y u
  refine ⟨h₁.trans (IsAlgebraCoaction.act_trivialAlgebra _ _), Points.ext_ofConv ?_⟩
  exact h₂.trans (IsAlgebraCoaction.act_self _ _ _)

/-- The map between the fibres of the trivial torsor commutes with the action. -/
theorem act_comp_pairMap {P : RightComodule k H (Q.A ⊗[k] H)}
    (hPe : P = (isAlgebraCoaction_trivialAlgebra (k := k) (H := H) (A := Q.A)).relTensor (R := k)
      (fun _ => rfl) (isAlgebraCoaction_regular k H) (isTorsor_regular k H).isInvariantOver)
    (hP : P.IsAlgebraCoaction) (hPD : P.IsInvariantOver D) {T : Type u} [CommRing T] [Algebra k T]
    (w : Q.A ⊗[D] (Q.A ⊗[k] H) →ₐ[k] T) (u : Points k H T) :
    (((isAlgebraCoaction_trivialAlgebra (k := k) (H := H) (A := Q.A)).isAlgebraCoaction_relTensor
      (fun _ => rfl) hP hPD).act w u).comp θ = hP.act (w.comp θ) u := by
  obtain ⟨h₁, h₂⟩ := IsAlgebraCoaction.act_relTensor (R := D)
    (isAlgebraCoaction_trivialAlgebra (k := k) (H := H) (A := Q.A)) (fun _ => rfl) hP hPD w u
  rw [IsAlgebraCoaction.act_trivialAlgebra] at h₁
  set v := ((isAlgebraCoaction_trivialAlgebra (k := k) (H := H)
    (A := Q.A)).isAlgebraCoaction_relTensor (fun _ => rfl) hP hPD).act w u
  change v.comp (pairFst Q) = w.comp (pairFst Q) at h₁
  change v.comp (pairSnd Q) = hP.act (w.comp (pairSnd Q)) u at h₂
  obtain ⟨g, hg, -⟩ := Q.existsUnique_act_eq _ _ (pairFst_comp_baseMap (H := H) Q)
  have hg' : Q.isAlgebraCoaction.act (w.comp (pairFst Q)) (pointsMap k H' w g) =
      w.comp ((pairSnd Q).comp Algebra.TensorProduct.includeLeft) := by
    rw [← hg]
    exact (Q.isAlgebraCoaction.comp_act w (pairFst Q) g).symm
  obtain ⟨h₃, h₄⟩ := act_tensorPoint hPe hP (w.comp (pairSnd Q)) u
  obtain ⟨h₅, h₆⟩ := act_tensorPoint hPe hP (w.comp θ) u
  refine tensorPoint_ext Q ?_ ?_
  · rw [AlgHom.comp_assoc, hθ, h₁, h₅, AlgHom.comp_assoc, hθ]
  · rw [hw v (pointsMap k H' w g) (by
        rw [h₁, hg', ← AlgHom.comp_assoc v, h₂, h₃, AlgHom.comp_assoc]),
      h₁, ← AlgHom.comp_assoc v, h₂, h₄, h₆, hw w _ hg', mul_assoc]
    rfl

/-- The map between the fibres of the trivial torsor is equivariant. -/
theorem isEquivariant_pairMap {P : RightComodule k H (Q.A ⊗[k] H)}
    (hPe : P = (isAlgebraCoaction_trivialAlgebra (k := k) (H := H) (A := Q.A)).relTensor (R := k)
      (fun _ => rfl) (isAlgebraCoaction_regular k H) (isTorsor_regular k H).isInvariantOver)
    (hP : P.IsAlgebraCoaction) (hPD : P.IsInvariantOver D)
    (θ' : Q.A ⊗[k] H →ₐ[Q.A] Q.A ⊗[D] (Q.A ⊗[k] H)) (hθ' : ∀ a, θ' a = θ a) :
    P.IsEquivariant ((isAlgebraCoaction_trivialAlgebra (k := k) (H := H) (A := Q.A)).relTensor
      (fun _ => rfl) hP hPD) (θ'.restrictScalars k).toLinearMap := by
  have e : (θ'.restrictScalars k).toLinearMap = θ.toLinearMap := LinearMap.ext hθ'
  rw [e]
  refine hP.isEquivariant_of_act (IsAlgebraCoaction.isAlgebraCoaction_relTensor _ _ _ _) ?_
  have h := act_comp_pairMap hθ hw hPe hP hPD
    (T := (Q.A ⊗[D] (Q.A ⊗[k] H)) ⊗[k] H) Algebra.TensorProduct.includeLeft
      (Points.ofAlgHom k H Algebra.TensorProduct.includeRight)
  rw [Points.coe_ofAlgHom] at h
  exact h

omit hθ hw in
variable (χ Q) in
/-- **Torsors can be induced along families of homomorphisms.** -/
theorem exists_homOver : ∃ U : AffineTorsor k H D, Nonempty (HomOver χ (AlgHom.id k D) U Q) := by
  have := Q.isTorsor.faithfullyFlat
  obtain ⟨θ, hθ, hw⟩ := exists_pairMap χ Q
  obtain ⟨P, hPe⟩ : ∃ P : RightComodule k H (Q.A ⊗[k] H),
      P = (isAlgebraCoaction_trivialAlgebra (k := k) (H := H) (A := Q.A)).relTensor (R := k)
        (fun _ => rfl) (isAlgebraCoaction_regular k H) (isTorsor_regular k H).isInvariantOver :=
    ⟨_, rfl⟩
  have hP : P.IsAlgebraCoaction := hPe ▸ IsAlgebraCoaction.isAlgebraCoaction_relTensor _ _ _ _
  have hE : hP.IsTorsor Q.A := by
    subst hPe
    exact (isTorsor_regular k H).baseChange Q.A
  have hPD : P.IsInvariantOver D := hE.isInvariantOver_of_tower
  let θ' : Q.A ⊗[k] H →ₐ[Q.A] Q.A ⊗[D] (Q.A ⊗[k] H) :=
    { θ with commutes' := fun a => DFunLike.congr_fun hθ a }
  obtain ⟨C, hC, hCt, hCe⟩ := hE.exists_descended
    (isDescentDatum_pairMap hθ hw θ' fun _ => rfl)
    (isEquivariant_pairMap hθ hw hPe hP hPD θ' fun _ => rfl)
  let U : AffineTorsor k H D := ⟨Algebra.descended θ', C, hC, hCt⟩
  let v : U.A →ₐ[k] Q.A ⊗[k] H := (Algebra.descended θ').val.restrictScalars k
  let e : Q.A ⊗[k] H →ₐ[k] Q.A :=
    Algebra.TensorProduct.lift (AlgHom.id k Q.A)
      ((Algebra.ofId k Q.A).comp (Bialgebra.counitAlgHom k H)) fun _ _ => Commute.all _ _
  have hel : e.comp Algebra.TensorProduct.includeLeft = AlgHom.id k Q.A :=
    AlgHom.ext fun a => by simp [e]
  have her : ∀ {T : Type u} [CommRing T] [Algebra k T] (x : Q.A →ₐ[k] T),
      Points.ofAlgHom k H ((x.comp e).comp Algebra.TensorProduct.includeRight) = 1 := fun x =>
    Points.ext_ofConv (AlgHom.ext fun a => by simp [e])
  refine ⟨U, ⟨⟨e.comp v, fun {T} _ _ x g => ?_, fun b => ?_⟩⟩⟩
  · obtain ⟨w, hw₁, hw₂⟩ := exists_pairPoint Q x ((Q.isAlgebraCoaction.act x g).comp e) fun b => by
      rw [AlgHom.comp_apply, show e (algebraMap D Q.A b ⊗ₜ 1) = algebraMap D Q.A b from
        DFunLike.congr_fun hel _]
      exact (Q.isAlgebraCoaction.act_algebraMap Q.isTorsor.isInvariantOver x g b).symm
    have h : w.comp θ = hP.act (x.comp e) (χ.hom (x.comp Q.baseMap) g : Points k H T) := by
      obtain ⟨h₁, h₂⟩ := act_tensorPoint hPe hP (x.comp e) (χ.hom (x.comp Q.baseMap) g)
      refine tensorPoint_ext Q ?_ ?_
      · rw [h₁, AlgHom.comp_assoc, hθ, hw₁, AlgHom.comp_assoc, hel, AlgHom.comp_id]
      · rw [hw w g (by
          rw [hw₁, ← AlgHom.comp_assoc, hw₂, AlgHom.comp_assoc, hel, AlgHom.comp_id]), hw₁,
          ← AlgHom.comp_assoc, hw₂, her, h₂, her, mul_one, one_mul]
    refine Eq.trans ?_ (hC.act_comp_of_isEquivariant hP (f := v) hCe (x.comp e) _)
    rw [← h, ← AlgHom.comp_assoc, ← hw₂]
    refine AlgHom.ext fun b => ?_
    exact congrArg w (Algebra.mem_descended.1 b.2).symm
  · exact DFunLike.congr_fun hel (algebraMap D Q.A b)

end Induced

end AffineTorsor

end HopfAlgebra

end

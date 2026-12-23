import Canon.Bordism.Higher.Stabilisation
import Canon.Lemmas.Bordism.Higher.ProductInterval
import Canon.Lemmas.Bordism.Higher.StrHomeomorph
import Canon.Lemmas.Bordism.Higher.StrSimplex

/-!
# The product of a family of framed bordisms with an open interval

The product `M × (0, 1)` of a family `M` of framed `n`-dimensional bordisms with the open unit
interval, in a new last box direction, is a family of framed `(n + 1)`-dimensional bordisms:
its vertical tangent spaces are those of `M` plus the new direction, and its framing is the
framing of `M` plus the identity of the new direction.  Its graph consists of the triples
`HigherBord.PBordFrGamma.IsStabilisation.graphPoint z t τ`, for `z` in the graph of `M`, a
number `t` strictly between `0` and `1` and a real number `τ`.

## Main definitions

* `HigherBord.PBordSimplex.verticalSpaceProdInterval σ x`: the vertical tangent space of the
  product is the vertical tangent space of the factor times the line.
* `HigherBord.euclideanSnoc n`: the linear isomorphism `ℝ^n × ℝ ≃ ℝ^(n+1)`.
* `HigherBord.StrSimplex.prodInterval σ`: the product of a framed simplex with the open unit
  interval.
-/

open Bundle

namespace HigherBord

variable {r n d l : ℕ} {k : Fin (d + 1) → ℕ}

/-- A vector is vertical at a point of the product of a family with the open unit interval
exactly when the vector without its last box coordinate is vertical for the family. -/
theorem PBordSimplex.mem_verticalSpace_prodInterval
    (σ : PBordSimplex r n d (fun i => k i.castSucc) l) {x : Total r (d + 1) l}
    (hx : x ∈ Total.prodInterval σ.M) (v : (Fin r → ℝ) × (Fin (d + 1) → ℝ)) :
    v ∈ verticalSpace (Total.prodInterval σ.M) x ↔
      ((v.1, fun i => v.2 i.castSucc) : (Fin r → ℝ) × (Fin d → ℝ)) ∈
        verticalSpace σ.M (Total.dropBox x) := by
  obtain ⟨-, c, F, -, hF, -⟩ := σ.submersion _ hx.1
  have hxM : Ambient.dropBox r d l x.toAmbient ∈ Total.toAmbient '' σ.M :=
    ⟨Total.dropBox x, hx.1, rfl⟩
  have hT := tangentSpace_preimage_linear (Ambient.dropBox r d l) hxM hF fun y => by
    obtain ⟨e, he⟩ := hF.2.1 y
    exact ⟨Ambient.snocBox e 0, by rw [Ambient.dropBox_snocBox]; exact he⟩
  unfold verticalSpace
  rw [Total.image_prodInterval,
    tangentSpace_inter_of_isOpen (Ambient.isOpen_lastBox_mem r d l) hx.2, hT]
  simp only [Submodule.mem_comap]
  rfl

/-- The vertical tangent space of the product of a family with the open unit interval is the
product of the vertical tangent space of the family with the line of the new box direction. -/
noncomputable def PBordSimplex.verticalSpaceProdInterval
    (σ : PBordSimplex r n d (fun i => k i.castSucc) l) (x : Total.prodInterval σ.M) :
    verticalSpace (Total.prodInterval σ.M) (x : Total r (d + 1) l) ≃ₗ[ℝ]
      verticalSpace σ.M (Total.dropBox (x : Total r (d + 1) l)) × ℝ where
  toFun v := (⟨(v.1.1, fun i => v.1.2 i.castSucc),
    (σ.mem_verticalSpace_prodInterval x.2 v.1).1 v.2⟩, v.1.2 (Fin.last d))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := ⟨(w.1.1.1, Fin.snoc (α := fun _ => ℝ) w.1.1.2 w.2),
    (σ.mem_verticalSpace_prodInterval x.2 _).2 (by
      have h : ((w.1.1.1, fun i : Fin d => (Fin.snoc (α := fun _ => ℝ) w.1.1.2 w.2 :
          Fin (d + 1) → ℝ) i.castSucc) : (Fin r → ℝ) × (Fin d → ℝ)) = w.1.1 :=
        Prod.ext rfl (funext fun i => by simp)
      rw [h]
      exact w.1.2)⟩
  left_inv v := Subtype.ext (Prod.ext rfl (funext fun i => by
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simp))
  right_inv w := Prod.ext (Subtype.ext (Prod.ext rfl (funext fun i => by simp))) (by simp)

/-- The linear isomorphism `ℝ^n × ℝ ≃ ℝ^(n+1)` that appends the number as the last
coordinate. -/
noncomputable def euclideanSnoc (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun p := WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp p.1) p.2)
  map_add' p q := by
    ext i
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simp
  map_smul' c p := by
    ext i
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simp
  invFun y := (WithLp.toLp 2 fun i => y i.castSucc, y (Fin.last n))
  left_inv p := by
    refine Prod.ext ?_ (by simp)
    ext i
    simp
  right_inv y := by
    ext i
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simp

@[simp]
theorem euclideanSnoc_apply (n : ℕ) (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    euclideanSnoc n p = WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp p.1) p.2) := rfl

/-- Appending a last coordinate is continuous. -/
theorem continuous_euclideanSnoc (n : ℕ) : Continuous (euclideanSnoc n) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  induction i using Fin.lastCases with
  | last => simpa using continuous_snd
  | cast i =>
    have h : Continuous fun p : EuclideanSpace ℝ (Fin n) × ℝ => WithLp.ofLp p.1 i :=
      (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)
    simpa using h

namespace StrSimplex

variable (σ : StrSimplex (EuclideanSpace ℝ (Fin n))
  (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) r n d (fun i => k i.castSucc) l)

/-- The point of the vertical tangent bundle of a family under a point of the vertical tangent
bundle of its product with the open unit interval: the last box coordinates of the point and of
the vector are forgotten. -/
def dropBoxVertical
    (q : verticalBundle (σ.toPBordSimplex.prodInterval (k := k)).M) : verticalBundle σ.M :=
  ⟨(Total.dropBox q.1.1, (q.1.2.1, fun i => q.1.2.2 i.castSucc)), q.2.1.1,
    (σ.toPBordSimplex.mem_verticalSpace_prodInterval q.2.1 q.1.2).1 q.2.2⟩

theorem continuous_dropBoxVertical : Continuous (σ.dropBoxVertical (k := k)) :=
  Continuous.subtype_mk
    ((Total.continuous_dropBox.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).prodMk
        (continuous_pi fun i => (continuous_apply i.castSucc).comp
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))) _

/-- The product of a family of framed `n`-dimensional bordisms with the open unit interval in a
new last box direction, a family of framed `(n + 1)`-dimensional bordisms: the framing of a
vertical tangent vector of the product is the framing of its part tangent to the family,
followed by its last box coordinate. -/
noncomputable def prodInterval :
    StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) r (n + 1) (d + 1) k l :=
  StrSimplex.ofContinuous (σ.toPBordSimplex.prodInterval (k := k)) (fun _ => PUnit.unit)
    continuous_const
    (fun x => (σ.toPBordSimplex.verticalSpaceProdInterval x).trans
      (((σ.triv ⟨Total.dropBox x.1, x.2.1⟩).prodCongr (LinearEquiv.refl ℝ ℝ)).trans
        (euclideanSnoc n)))
    (by
      have h1 : Continuous fun q : verticalBundle (σ.toPBordSimplex.prodInterval (k := k)).M =>
          (TotalSpace.toProd PUnit (EuclideanSpace ℝ (Fin n)) (σ.total (σ.dropBoxVertical q))).2 :=
        continuous_snd.comp ((Bundle.Trivial.isInducing_toProd PUnit.{1}
          (EuclideanSpace ℝ (Fin n))).continuous.comp
            (σ.continuous_total.comp σ.continuous_dropBoxVertical))
      have h2 : Continuous fun q : verticalBundle (σ.toPBordSimplex.prodInterval (k := k)).M =>
          euclideanSnoc n ((TotalSpace.toProd PUnit (EuclideanSpace ℝ (Fin n))
            (σ.total (σ.dropBoxVertical q))).2, q.1.2.2 (Fin.last d)) :=
        (continuous_euclideanSnoc n).comp (h1.prodMk ((continuous_apply (Fin.last d)).comp
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))
      exact (Bundle.Trivial.isInducing_toProd PUnit.{1}
        (EuclideanSpace ℝ (Fin (n + 1)))).continuous_iff.2 (continuous_const.prodMk h2))

@[simp]
theorem prodInterval_I : (σ.prodInterval (k := k)).I = prodIntervals σ.I := rfl

@[simp]
theorem prodInterval_M : (σ.prodInterval (k := k)).M = Total.prodInterval σ.M := rfl

/-- The framing of the product at a vertical tangent vector: the framing of the family at the
vector without its last box coordinate, followed by that coordinate. -/
theorem prodInterval_total (q : verticalBundle (σ.prodInterval (k := k)).M) :
    (σ.prodInterval (k := k)).total q = ⟨PUnit.unit, euclideanSnoc n
      ((TotalSpace.toProd PUnit (EuclideanSpace ℝ (Fin n)) (σ.total (σ.dropBoxVertical q))).2,
        q.1.2.2 (Fin.last d))⟩ :=
  rfl

/-- The graph of the product of a family of framed bordisms with the open unit interval: the
triples of a point `(x, t)`, a vector `(w, τ)` and the value `(e, τ)`, for `(x, w, e)` in the
graph of the family, a number `t` strictly between `0` and `1` and a real number `τ`. -/
theorem graphInf_prodInterval {k : Fin (n + 1) → ℕ}
    (σ : StrSimplex (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      r n n (fun i => k i.castSucc) l) :
    (σ.prodInterval (k := k)).graphInf =
      {z | ∃ z₀ ∈ σ.graphInf, ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ τ : ℝ,
        z = PBordFrGamma.IsStabilisation.graphPoint z₀ t τ} := by
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨_, ⟨σ.dropBoxVertical q, rfl⟩, q.1.1.2.1 (Fin.last n), q.2.1.2,
      q.1.2.2 (Fin.last n), ?_⟩
    refine Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) (Prod.ext rfl ?_)) rfl
    · exact (Fin.snoc_init_self (α := fun _ => ℝ) q.1.1.2.1).symm
    · exact (Fin.snoc_init_self (α := fun _ => ℝ) q.1.2.2).symm
  · rintro ⟨_, ⟨q, rfl⟩, t, ht, τ, rfl⟩
    have hd : Total.dropBox ((q.1.1.1, Fin.snoc (α := fun _ => ℝ) q.1.1.2.1 t, q.1.1.2.2) :
        Total r (n + 1) l) = q.1.1 :=
      Prod.ext rfl (Prod.ext (funext fun i => by simp [Total.dropBox]) rfl)
    have hxM : ((q.1.1.1, Fin.snoc (α := fun _ => ℝ) q.1.1.2.1 t, q.1.1.2.2) :
        Total r (n + 1) l) ∈ Total.prodInterval σ.M := by
      refine ⟨hd.symm ▸ q.2.1, ?_⟩
      simpa using ht
    have hvd : ((q.1.2.1, fun i : Fin n => (Fin.snoc (α := fun _ => ℝ) q.1.2.2 τ :
        Fin (n + 1) → ℝ) i.castSucc) : (Fin r → ℝ) × (Fin n → ℝ)) = q.1.2 :=
      Prod.ext rfl (funext fun i => by simp)
    have hv : ((q.1.2.1, Fin.snoc (α := fun _ => ℝ) q.1.2.2 τ) :
        (Fin r → ℝ) × (Fin (n + 1) → ℝ)) ∈ verticalSpace (Total.prodInterval σ.M)
          ((q.1.1.1, Fin.snoc (α := fun _ => ℝ) q.1.1.2.1 t, q.1.1.2.2) : Total r (n + 1) l) := by
      refine (σ.toPBordSimplex.mem_verticalSpace_prodInterval hxM _).2 ?_
      rw [hvd, hd]
      exact q.2.2
    let q' : verticalBundle (σ.prodInterval (k := k)).M :=
      ⟨(((q.1.1.1, Fin.snoc (α := fun _ => ℝ) q.1.1.2.1 t, q.1.1.2.2) : Total r (n + 1) l),
        ((q.1.2.1, Fin.snoc (α := fun _ => ℝ) q.1.2.2 τ) : (Fin r → ℝ) × (Fin (n + 1) → ℝ))),
        hxM, hv⟩
    have hq : σ.total (σ.dropBoxVertical q') = σ.total q := σ.total_congr (Prod.ext hd hvd)
    refine ⟨q', Prod.ext rfl ?_⟩
    change (σ.prodInterval (k := k)).total q' = _
    rw [prodInterval_total, hq]
    have hlast : (q'.1.2.2 (Fin.last n) : ℝ) = τ := by simp [q']
    rw [hlast]
    rfl

end StrSimplex

end HigherBord

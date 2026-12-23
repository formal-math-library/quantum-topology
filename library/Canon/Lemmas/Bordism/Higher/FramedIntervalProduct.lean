import Canon.Bordism.Higher.Framed
import Canon.Lemmas.Bordism.Higher.IntervalProduct

/-!
# The product of a family of framed bordisms with an open interval

The product with an open interval `(a, b)` of a family of framed `n`-dimensional bordisms
embedded in `ℝ^r × ℝ^d` is a family of framed `(n + 1)`-dimensional bordisms embedded in
`ℝ^r × ℝ^(d+1)`: a vertical tangent vector of the product is a vertical tangent vector of the
given family together with a number, its component in the new direction, and a linear
isomorphism `g` from `ℝ^n × ℝ` onto `ℝ^(n+1)` turns the framing of the given family into a
framing of the product.  In `ℝ^∞` the graph of the product consists of the products of the
points of the graph of the given family.

## Main definitions

* `HigherBord.StrSimplex.timesInterval σ a b hab g`: the product of the framed family `σ`
  with the open interval `(a, b)`, framed through `g`.
* `HigherBord.GraphInf.timesPoint g z t τ`, `HigherBord.GraphInf.timesInterval g a b G`: the
  product of a point of the graph space with a point `t` of the interval and a tangent vector
  `τ` of it, and the set of all these products for a set `G`.

## Main results

* `HigherBord.StrSimplex.graphInf_timesInterval`: the graph of the product.
-/

open Bundle

namespace HigherBord

variable {r n d l : ℕ} {K : Fin (d + 1) → ℕ}

/-- A vector is vertical at a point of the product of a family of bordisms with an open
interval exactly when the vector of its components other than the last box coordinate is
vertical for the given family. -/
theorem PBordSimplex.mem_verticalSpace_timesInterval
    (σ : PBordSimplex r n d (fun i => K i.castSucc) l) (a b : ℝ) (hab : a < b)
    {x : Total r (d + 1) l} (hx : x ∈ (σ.timesInterval a b hab).M)
    (v : (Fin r → ℝ) × (Fin (d + 1) → ℝ)) :
    v ∈ verticalSpace (σ.timesInterval a b hab).M x ↔
      ((v.1, fun i => v.2 i.castSucc) : (Fin r → ℝ) × (Fin d → ℝ)) ∈
        verticalSpace σ.M x.initBox := by
  obtain ⟨-, c, F, -, hF, -⟩ := σ.submersion _ hx.1
  have hM : Total.toAmbient '' (σ.timesInterval a b hab).M =
      Ambient.initBox r d l ⁻¹' (Total.toAmbient '' σ.M) ∩
        {e | Ambient.lastBoxCoord r d l e ∈ Set.Ioo a b} := Total.image_initBox_preimage a b σ.M
  have hxM : Ambient.initBox r d l x.toAmbient ∈ Total.toAmbient '' σ.M :=
    ⟨x.initBox, hx.1, rfl⟩
  have hT := tangentSpace_preimage_linear (Ambient.initBox r d l) hxM hF (fun y => by
    obtain ⟨e, he⟩ := hF.2.1 y
    exact ⟨Ambient.addBox 0 e, by rw [Ambient.initBox_addBox]; exact he⟩)
  unfold verticalSpace
  rw [hM, tangentSpace_inter_of_isOpen (Ambient.isOpen_lastBoxCoord_mem_Ioo a b) hx.2, hT]
  simp only [Submodule.mem_comap]
  rfl

/-- The vertical tangent space of the product of a family of bordisms with an open interval
is the product of the vertical tangent space of the given family with the line: a vector goes
to the vector of its components other than the last box coordinate, and to that coordinate. -/
noncomputable def PBordSimplex.verticalSpaceTimesInterval
    (σ : PBordSimplex r n d (fun i => K i.castSucc) l) (a b : ℝ) (hab : a < b)
    (x : (σ.timesInterval a b hab).M) :
    verticalSpace (σ.timesInterval a b hab).M x ≃ₗ[ℝ]
      verticalSpace σ.M (Total.initBox x.1) × ℝ where
  toFun v := (⟨(v.1.1, fun i => v.1.2 i.castSucc),
    (σ.mem_verticalSpace_timesInterval a b hab x.2 v.1).1 v.2⟩, v.1.2 (Fin.last d))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := ⟨(w.1.1.1, Fin.snoc (α := fun _ => ℝ) w.1.1.2 w.2),
    (σ.mem_verticalSpace_timesInterval a b hab x.2 _).2 (by simp)⟩
  left_inv v := Subtype.ext (Prod.ext rfl (funext fun i => by
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp))
  right_inv w := Prod.ext (Subtype.ext (Prod.ext rfl (funext fun i => by simp))) (by simp)

/-- The product with the open interval `(a, b)` of a family of framed `n`-dimensional
bordisms embedded in `ℝ^r × ℝ^d`, as a family of framed `(n + 1)`-dimensional bordisms
embedded in `ℝ^r × ℝ^(d+1)`: the framing sends a vertical tangent vector of the product to
the image under the linear isomorphism `g` of the pair of the frame coordinates, in the given
family, of its components other than the last box coordinate, and of that coordinate. -/
noncomputable def StrSimplex.timesInterval
    (σ : StrSimplex (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      r n d (fun i => K i.castSucc) l) (a b : ℝ) (hab : a < b)
    (g : (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) r (n + 1) (d + 1) K l :=
  StrSimplex.ofContinuous (σ.toPBordSimplex.timesInterval a b hab) (fun _ => PUnit.unit)
    continuous_const
    (fun x => (σ.toPBordSimplex.verticalSpaceTimesInterval a b hab x).trans
      (((σ.triv ⟨Total.initBox x.1, x.2.1⟩).prodCongr (LinearEquiv.refl ℝ ℝ)).trans g))
    (by
      let φ : verticalBundle (σ.toPBordSimplex.timesInterval a b hab).M → verticalBundle σ.M :=
        fun p => ⟨(Total.initBox p.1.1, (p.1.2.1, fun i => p.1.2.2 i.castSucc)), p.2.1.1,
          (σ.toPBordSimplex.mem_verticalSpace_timesInterval a b hab p.2.1 p.1.2).1 p.2.2⟩
      have hφ : Continuous φ := by
        apply Continuous.subtype_mk
        exact (Total.continuous_initBox.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          ((continuous_fst.prodMk (continuous_pi fun i : Fin d =>
            (continuous_apply i.castSucc).comp continuous_snd)).comp
              (continuous_snd.comp continuous_subtype_val))
      have h1 : Continuous fun p : verticalBundle (σ.toPBordSimplex.timesInterval a b hab).M =>
          TotalSpace.trivialSnd PUnit (EuclideanSpace ℝ (Fin n)) (σ.total (φ p)) :=
        (continuous_snd.comp
          (Bundle.Trivial.homeomorphProd PUnit (EuclideanSpace ℝ (Fin n))).continuous).comp
            (σ.continuous_total.comp hφ)
      have h2 : Continuous fun p : verticalBundle (σ.toPBordSimplex.timesInterval a b hab).M =>
          p.1.2.2 (Fin.last d) :=
        (continuous_apply (Fin.last d)).comp
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
      have hg : Continuous g := g.toLinearMap.continuous_of_finiteDimensional
      exact (FiberBundle.continuous_totalSpaceMk (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) PUnit.unit).comp
          (hg.comp (h1.prodMk h2)))

/-- The intervals of the product of a framed family with an open interval: those of the given
family in the first `d` directions, and the constant interval in the last one. -/
theorem StrSimplex.timesInterval_I
    (σ : StrSimplex (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      r n d (fun i => K i.castSucc) l) (a b : ℝ) (hab : a < b)
    (g : (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    (σ.timesInterval a b hab g).I =
      IntSimplex.snocFamily σ.I (IntSimplex.constFamily (K (Fin.last d)) l a b hab) := rfl

/-- The total map of the product of a framed family with an open interval. -/
theorem StrSimplex.timesInterval_total
    (σ : StrSimplex (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      r n d (fun i => K i.castSucc) l) (a b : ℝ) (hab : a < b)
    (g : (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (q : verticalBundle (σ.timesInterval a b hab g).M) :
    (σ.timesInterval a b hab g).total q =
      ⟨PUnit.unit, g (TotalSpace.trivialSnd PUnit (EuclideanSpace ℝ (Fin n))
        (σ.total ⟨(Total.initBox q.1.1, (q.1.2.1, fun i => q.1.2.2 i.castSucc)), q.2.1.1,
          (σ.toPBordSimplex.mem_verticalSpace_timesInterval a b hab q.2.1 q.1.2).1 q.2.2⟩),
        q.1.2.2 (Fin.last d))⟩ :=
  rfl

/-- The product of a point of the graph space of framed families of `n`-dimensional bordisms
with a number `t`, the new last box coordinate of the point, and a number `τ`, the new last
box coordinate of the vector: the frame coordinates of the new vector are the image under `g`
of the pair of the given frame coordinates and of `τ`. -/
def GraphInf.timesPoint (g : (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (z : GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      d l) (t τ : ℝ) :
    GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (d + 1) l :=
  (((z.1.1.1, Fin.snoc (α := fun _ => ℝ) z.1.1.2.1 t, z.1.1.2.2),
      (z.1.2.1, Fin.snoc (α := fun _ => ℝ) z.1.2.2 τ)),
    ⟨PUnit.unit, g (TotalSpace.trivialSnd PUnit (EuclideanSpace ℝ (Fin n)) z.2, τ)⟩)

/-- The product of a subset `G` of the graph space of framed families of `n`-dimensional
bordisms with the open interval `(a, b)`: the products of the points of `G` with the numbers
strictly between `a` and `b` and with all real numbers. -/
def GraphInf.timesInterval
    (g : (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) (a b : ℝ)
    (G : Set (GraphInf (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) d l)) :
    Set (GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (d + 1) l) :=
  {z | ∃ z₀ ∈ G, ∃ t ∈ Set.Ioo a b, ∃ τ : ℝ, z = GraphInf.timesPoint g z₀ t τ}

/-- The graph in `ℝ^∞` of the product of a framed family with an open interval is the product
of the graph of the family with the interval. -/
theorem StrSimplex.graphInf_timesInterval
    (σ : StrSimplex (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      r n d (fun i => K i.castSucc) l) (a b : ℝ) (hab : a < b)
    (g : (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    (σ.timesInterval a b hab g).graphInf = GraphInf.timesInterval g a b σ.graphInf := by
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    have hv := (σ.toPBordSimplex.mem_verticalSpace_timesInterval a b hab q.2.1 q.1.2).1 q.2.2
    refine ⟨_, ⟨⟨(Total.initBox q.1.1, (q.1.2.1, fun i => q.1.2.2 i.castSucc)), q.2.1.1, hv⟩,
      rfl⟩, q.1.1.2.1 (Fin.last d), q.2.1.2, q.1.2.2 (Fin.last d), ?_⟩
    refine Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) (Prod.ext rfl ?_)) ?_
    · exact (Fin.snoc_init_self (α := fun _ => ℝ) q.1.1.2.1).symm
    · exact (Fin.snoc_init_self (α := fun _ => ℝ) q.1.2.2).symm
    · exact σ.timesInterval_total a b hab g q
  · rintro ⟨_, ⟨q, rfl⟩, t, ht, τ, rfl⟩
    have hd : Total.initBox (q.1.1.1, Fin.snoc (α := fun _ => ℝ) q.1.1.2.1 t, q.1.1.2.2) =
        q.1.1 := Prod.ext rfl (Prod.ext (funext fun i => by simp [Total.initBox]) rfl)
    have hxM : ((q.1.1.1, Fin.snoc (α := fun _ => ℝ) q.1.1.2.1 t, q.1.1.2.2) :
        Total r (d + 1) l) ∈ (σ.toPBordSimplex.timesInterval a b hab).M :=
      ⟨hd.symm ▸ q.2.1, by simpa using ht⟩
    have hvd : ((q.1.2.1, fun i => (Fin.snoc (α := fun _ => ℝ) q.1.2.2 τ : Fin (d + 1) → ℝ)
        i.castSucc) : (Fin r → ℝ) × (Fin d → ℝ)) = q.1.2 :=
      Prod.ext rfl (funext fun i => by simp)
    have hv : ((q.1.2.1, Fin.snoc (α := fun _ => ℝ) q.1.2.2 τ) :
        (Fin r → ℝ) × (Fin (d + 1) → ℝ)) ∈
        verticalSpace (σ.toPBordSimplex.timesInterval a b hab).M
          (q.1.1.1, Fin.snoc (α := fun _ => ℝ) q.1.1.2.1 t, q.1.1.2.2) := by
      refine (σ.toPBordSimplex.mem_verticalSpace_timesInterval a b hab hxM _).2 ?_
      rw [hvd, hd]
      exact q.2.2
    refine ⟨⟨(((q.1.1.1, Fin.snoc (α := fun _ => ℝ) q.1.1.2.1 t, q.1.1.2.2) :
      Total r (d + 1) l), ((q.1.2.1, Fin.snoc (α := fun _ => ℝ) q.1.2.2 τ) :
        (Fin r → ℝ) × (Fin (d + 1) → ℝ))), hxM, hv⟩, ?_⟩
    refine Prod.ext rfl ?_
    change (σ.timesInterval a b hab g).total _ = _
    rw [StrSimplex.timesInterval_total]
    have ht : σ.total ⟨(Total.initBox (q.1.1.1, Fin.snoc (α := fun _ => ℝ) q.1.1.2.1 t,
        q.1.1.2.2), (q.1.2.1, fun i => (Fin.snoc (α := fun _ => ℝ) q.1.2.2 τ :
          Fin (d + 1) → ℝ) i.castSucc)), hxM.1,
        (σ.toPBordSimplex.mem_verticalSpace_timesInterval a b hab hxM _).1 hv⟩ = σ.total q :=
      σ.total_congr (Prod.ext hd hvd)
    simp only [GraphInf.timesPoint, Fin.snoc_last]
    rw [ht]

/-! ### Tuples of disjoint framed bordisms -/

section Tuples

variable {m m' l' : ℕ}

/-- The product of points of the graph space commutes with the maps of graph spaces induced by
maps of vertex sets. -/
theorem GraphInf.map_timesPoint
    (g : (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (f : Fin (l' + 1) → Fin (l + 1))
    (z : GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      d l') (t τ : ℝ) :
    GraphInf.map f (GraphInf.timesPoint g z t τ) =
      GraphInf.timesPoint g (GraphInf.map f z) t τ := rfl

/-- The preimage, under the map of graph spaces induced by a map of vertex sets, of the
product of a set with an open interval is the product of the preimage. -/
theorem GraphInf.preimage_map_timesInterval
    (g : (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) (a b : ℝ)
    (f : Fin (l' + 1) → Fin (l + 1))
    (G : Set (GraphInf (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) d l)) :
    GraphInf.map f ⁻¹' GraphInf.timesInterval g a b G =
      GraphInf.timesInterval g a b (GraphInf.map f ⁻¹' G) := by
  ext z
  constructor
  · rintro ⟨z₀, hz₀, t, ht, τ, hz⟩
    have h1 : z.1.1.1 = z₀.1.1.1 := congrArg (fun y => y.1.1.1) hz
    have h2 : z.1.1.2.1 = Fin.snoc (α := fun _ => ℝ) z₀.1.1.2.1 t :=
      congrArg (fun y => y.1.1.2.1) hz
    have h3 : ExtSimplex.map f z.1.1.2.2 = z₀.1.1.2.2 := congrArg (fun y => y.1.1.2.2) hz
    have h4 : z.1.2 = (z₀.1.2.1, Fin.snoc (α := fun _ => ℝ) z₀.1.2.2 τ) :=
      congrArg (fun y => y.1.2) hz
    have h5 : z.2 = ⟨PUnit.unit,
        g (TotalSpace.trivialSnd PUnit (EuclideanSpace ℝ (Fin n)) z₀.2, τ)⟩ :=
      congrArg (fun y => y.2) hz
    refine ⟨(((z₀.1.1.1, z₀.1.1.2.1, z.1.1.2.2), z₀.1.2), z₀.2), ?_, t, ht, τ, ?_⟩
    · have : GraphInf.map f ((((z₀.1.1.1, z₀.1.1.2.1, z.1.1.2.2), z₀.1.2), z₀.2) :
          GraphInf (EuclideanSpace ℝ (Fin n))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) d l') = z₀ :=
        Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl h3)) rfl) rfl
      exact Set.mem_preimage.2 (this ▸ hz₀)
    · exact Prod.ext (Prod.ext (Prod.ext h1 (Prod.ext h2 rfl)) h4) h5
  · rintro ⟨z₀, hz₀, t, ht, τ, rfl⟩
    exact ⟨GraphInf.map f z₀, hz₀, t, ht, τ, rfl⟩

/-- Products with an open interval of sets with disjoint supports have disjoint supports. -/
theorem GraphInf.disjoint_support_timesInterval
    (g : (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) (a b : ℝ)
    {G G' : Set (GraphInf (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) d l)}
    (h : Disjoint (GraphInf.support (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) G)
      (GraphInf.support (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) G')) :
    Disjoint (GraphInf.support (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (GraphInf.timesInterval g a b G))
      (GraphInf.support (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1))))
        (GraphInf.timesInterval g a b G')) := by
  refine Set.disjoint_left.2 ?_
  rintro y ⟨z, ⟨z₀, hz₀, t, ht, τ, rfl⟩, rfl⟩ ⟨z', ⟨z₀', hz₀', t', ht', τ', rfl⟩, hzz'⟩
  refine Set.disjoint_left.1 h ⟨z₀, hz₀, rfl⟩ ⟨z₀', hz₀', ?_⟩
  have h1 : z₀'.1.1.1 = z₀.1.1.1 := congrArg (fun y => y.1) hzz'
  have h2 : (Fin.snoc (α := fun _ => ℝ) z₀'.1.1.2.1 t' : Fin (d + 1) → ℝ) =
      Fin.snoc (α := fun _ => ℝ) z₀.1.1.2.1 t := congrArg (fun y => y.2.1) hzz'
  have h3 : z₀'.1.1.2.2 = z₀.1.1.2.2 := congrArg (fun y => y.2.2) hzz'
  have h2' : z₀'.1.1.2.1 = z₀.1.1.2.1 := by
    have := congrArg (Fin.init (α := fun _ => ℝ)) h2
    simpa using this
  exact Prod.ext h1 (Prod.ext h2' h3)

/-- The intervals of a tuple of disjoint framed bordisms, with the constant interval in a new
last direction, and the products of its graphs with an open interval form a tuple again. -/
theorem StableStrTuple.timesInterval_property (a b : ℝ) (hab : a < b)
    (g : (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d m (fun i => K i.castSucc) l) :
    (∃ r : ℕ, ∀ β : Fin m, ∃ σ : StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) r (n + 1) (d + 1) K l,
        σ.I = IntSimplex.snocFamily p.1.1 (IntSimplex.constFamily (K (Fin.last d)) l a b hab) ∧
          σ.graphInf = GraphInf.timesInterval g a b (p.1.2 β)) ∧
      Pairwise (Function.onFun Disjoint fun β =>
        GraphInf.support (EuclideanSpace ℝ (Fin (n + 1)))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1))))
          (GraphInf.timesInterval g a b (p.1.2 β))) := by
  obtain ⟨⟨r, h⟩, hdisj⟩ := p.2
  refine ⟨⟨r, fun β => ?_⟩, fun β β' hββ' =>
    GraphInf.disjoint_support_timesInterval g a b (hdisj hββ')⟩
  obtain ⟨σ, hI, hG⟩ := h β
  refine ⟨σ.timesInterval a b hab g, ?_, ?_⟩
  · rw [← hI]
    rfl
  · rw [← hG]
    exact σ.graphInf_timesInterval a b hab g

/-- The product of a tuple of disjoint framed `n`-dimensional bordisms with the open interval
`(a, b)`, a tuple of disjoint framed `(n + 1)`-dimensional bordisms with one more box
direction: the intervals are kept in the first `d` directions, all the intervals in the new
last direction are the interval from `a` to `b`, and the graph of each entry is replaced by
its product with the interval, framed through `g`. -/
def StableStrTuple.timesInterval (a b : ℝ) (hab : a < b)
    (g : (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d m (fun i => K i.castSucc) l) :
    StableStrTuple (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) (d + 1) m K l :=
  ⟨(IntSimplex.snocFamily p.1.1 (IntSimplex.constFamily (K (Fin.last d)) l a b hab),
      fun β => GraphInf.timesInterval g a b (p.1.2 β)),
    StableStrTuple.timesInterval_property a b hab g p⟩

/-- The intervals of a product with an open interval in the first `d` directions are those of
the given tuple. -/
theorem StableStrTuple.timesInterval_I_castSucc (a b : ℝ) (hab : a < b)
    (g : (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d m (fun i => K i.castSucc) l)
    (i : Fin d) : (p.timesInterval a b hab g).1.1 i.castSucc = p.1.1 i :=
  IntSimplex.snocFamily_castSucc _ _ i

/-- The intervals of a product with the open interval `(a, b)` in the last direction are all
the interval from `a` to `b`. -/
theorem StableStrTuple.timesInterval_I_last (a b : ℝ) (hab : a < b)
    (g : (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d m (fun i => K i.castSucc) l) :
    (p.timesInterval a b hab g).1.1 (Fin.last d) =
      IntSimplex.constFamily (K (Fin.last d)) l a b hab :=
  IntSimplex.snocFamily_last _ _

/-- The graphs of a product with an open interval are the products of the graphs. -/
theorem StableStrTuple.timesInterval_graph (a b : ℝ) (hab : a < b)
    (g : (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d m (fun i => K i.castSucc) l)
    (β : Fin m) :
    (p.timesInterval a b hab g).1.2 β = GraphInf.timesInterval g a b (p.1.2 β) := rfl

/-- The product with an open interval commutes with the spatial structure maps. -/
theorem StableStrTuple.timesInterval_spatial (a b : ℝ) (hab : a < b)
    (g : (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (f : Fin (l' + 1) → Fin (l + 1))
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d m (fun i => K i.castSucc) l) :
    (p.timesInterval a b hab g).spatial f = (p.spatial f).timesInterval a b hab g := by
  refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun β => ?_))
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · change (IntSimplex.snocFamily p.1.1 _ (Fin.last d)).spatial f =
        IntSimplex.snocFamily (fun i => (p.1.1 i).spatial f) _ (Fin.last d)
      rw [IntSimplex.snocFamily_last, IntSimplex.snocFamily_last]
      rfl
    · change (IntSimplex.snocFamily p.1.1 _ i.castSucc).spatial f =
        IntSimplex.snocFamily (fun i => (p.1.1 i).spatial f) _ i.castSucc
      rw [IntSimplex.snocFamily_castSucc, IntSimplex.snocFamily_castSucc]
  · exact GraphInf.preimage_map_timesInterval g a b f (p.1.2 β)

/-- The intervals of a product with an open interval, selected along monotone maps, are the
intervals selected in the first `d` directions with the constant interval in the last one. -/
theorem IntSimplex.snocFamily_reindex {K' : Fin (d + 1) → ℕ} (a b : ℝ) (hab : a < b)
    (h : ∀ i : Fin (d + 1), Fin (K' i + 1) →o Fin (K i + 1))
    (I : ∀ i : Fin d, IntSimplex (K i.castSucc) l) :
    (fun i => (IntSimplex.snocFamily I
        (IntSimplex.constFamily (K (Fin.last d)) l a b hab) i).reindex (h i)) =
      IntSimplex.snocFamily (fun i => (I i).reindex (h i.castSucc))
        (IntSimplex.constFamily (K' (Fin.last d)) l a b hab) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [IntSimplex.snocFamily_last, IntSimplex.snocFamily_last]
    rfl
  · rw [IntSimplex.snocFamily_castSucc, IntSimplex.snocFamily_castSucc]

/-- The product with an open interval commutes with the simplicial structure maps: selecting
intervals of the product is selecting intervals in the first `d` directions. -/
theorem StableStrTuple.timesInterval_reindex {K' : Fin (d + 1) → ℕ} (a b : ℝ) (hab : a < b)
    (g : (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (h : ∀ i : Fin (d + 1), Fin (K' i + 1) →o Fin (K i + 1))
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d m (fun i => K i.castSucc) l) :
    (p.timesInterval a b hab g).reindex h =
      (p.reindex fun i => h i.castSucc).timesInterval a b hab g := by
  have hI := IntSimplex.snocFamily_reindex a b hab h p.1.1
  refine Subtype.ext (Prod.ext hI (funext fun β => ?_))
  change GraphInf.timesInterval g a b (p.1.2 β) ∩ {z | z.1.1.2 ∈ boxFamily fun i =>
      (IntSimplex.snocFamily p.1.1 (IntSimplex.constFamily (K (Fin.last d)) l a b hab)
        i).reindex (h i)} =
    GraphInf.timesInterval g a b (p.1.2 β ∩ {z | z.1.1.2 ∈ boxFamily fun i =>
      (p.1.1 i).reindex (h i.castSucc)})
  rw [hI]
  ext z
  constructor
  · rintro ⟨⟨z₀, hz₀, t, ht, τ, rfl⟩, hbox⟩
    obtain ⟨hb, -, -⟩ := (mem_boxFamily_snocFamily _ _ _).1 hbox
    refine ⟨z₀, ⟨hz₀, ?_⟩, t, ht, τ, rfl⟩
    simpa [GraphInf.timesPoint] using hb
  · rintro ⟨z₀, ⟨hz₀, hb⟩, t, ht, τ, rfl⟩
    refine ⟨⟨z₀, hz₀, t, ht, τ, rfl⟩, (mem_boxFamily_snocFamily _ _ _).2 ⟨?_, ?_, ?_⟩⟩
    · simpa [GraphInf.timesPoint] using hb
    · simpa [GraphInf.timesPoint, IntSimplex.constFamily] using ht.1
    · simpa [GraphInf.timesPoint, IntSimplex.constFamily] using ht.2

/-- The product with an open interval commutes with the action of the maps of pointed
sets. -/
theorem StableStrTuple.timesInterval_gamma (a b : ℝ) (hab : a < b)
    (g : (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (f : Fin (m + 1) → Fin (m' + 1))
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d m (fun i => K i.castSucc) l) :
    (p.timesInterval a b hab g).gamma f = (p.gamma f).timesInterval a b hab g := by
  refine Subtype.ext (Prod.ext rfl (funext fun j => ?_))
  change (⋃ β : Fin m, ⋃ (_ : f β.succ = j.succ), GraphInf.timesInterval g a b (p.1.2 β)) =
    GraphInf.timesInterval g a b (⋃ β : Fin m, ⋃ (_ : f β.succ = j.succ), p.1.2 β)
  ext z
  simp only [GraphInf.timesInterval, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨β, hβ, z₀, hz₀, rest⟩
    exact ⟨z₀, ⟨β, hβ, hz₀⟩, rest⟩
  · rintro ⟨z₀, ⟨β, hβ, hz₀⟩, rest⟩
    exact ⟨β, hβ, z₀, hz₀, rest⟩

end Tuples

end HigherBord

import Canon.Lemmas.Cluster.MutationFinite.ExtensionCheck

/-!
# The extensions of the representative of type `X₆` by one vertex

A certificate that every nonzero extension of the representative with entries at most two in
absolute value reaches `X₇` or has an unbounded class.
-/

namespace Cluster.Quiv

/-- A part of the certificate: the rows that begin with `[-2]`. -/
def extTreeSixXPart1 : ExtTree :=
  (.branch
    (.big [0, 1, 6] [1] 2 0)
    (.big [0, 1, 6] [1] 2 0)
    (.big [0, 1, 6] [1, 0, 2] 1 0)
    (.big [0, 1, 6] [2] 1 0)
    (.big [0, 1, 6] [2] 1 0))

/-- The part for the rows that begin with `[-2]` is correct. -/
theorem check_extTreeSixXPart1 :
    extTreeSixXPart1.check (repRows .X₆) (ExceptionalType.rank .X₆)
      [.X₇] [-2] = true := by
  decide +kernel

/-- A part of the certificate: the rows that begin with `[-1]`. -/
def extTreeSixXPart2 : ExtTree :=
  (.branch
    (.big [0, 1, 6] [1] 2 0)
    (.branch
      (.big [0, 2, 6] [0] 2 1)
      (.big [1, 2, 6] [1] 2 0)
      (.big [0, 1, 2, 6] [1, 2, 3] 1 0)
      (.big [1, 2, 6] [2] 1 0)
      (.big [1, 2, 6] [2] 1 0))
    (.branch
      (.big [0, 2, 6] [0] 2 1)
      (.big [0, 1, 2, 6] [2, 0] 3 1)
      (.branch
        (.big [0, 3, 6] [1] 2 0)
        (.big [0, 2, 3, 6] [2, 0, 3] 1 0)
        (.branch
          (.big [0, 4, 6] [0] 2 1)
          (.big [0, 3, 4, 6] [2, 0] 3 1)
          (.branch
            (.big [0, 5, 6] [1] 2 0)
            (.big [0, 4, 5, 6] [2, 0, 3] 1 0)
            (.big [0, 1, 2, 4, 5, 6] [0, 1, 2, 4, 3] 5 4)
            (.big [0, 4, 5, 6] [3, 0, 2] 1 0)
            (.big [0, 5, 6] [2] 1 0))
          (.big [3, 4, 6] [0, 1, 0] 2 1)
          (.big [3, 4, 6] [0, 1] 2 0))
        (.big [0, 2, 3, 6] [3, 0, 2] 1 0)
        (.big [0, 3, 6] [2] 1 0))
      (.big [1, 2, 6] [0, 1, 0] 2 1)
      (.big [1, 2, 6] [0, 1] 2 0))
    (.branch
      (.big [0, 2, 6] [0] 2 1)
      (.branch
        (.big [0, 3, 6] [1] 2 0)
        (.big [0, 2, 3, 6] [0, 2] 3 1)
        (.big [0, 2, 3, 6] [0, 2, 1, 3] 2 1)
        (.big [0, 2, 3, 6] [0, 3] 2 1)
        (.big [0, 3, 6] [2] 1 0))
      (.big [1, 2, 6] [0, 1] 2 0)
      (.big [1, 2, 6] [0] 2 1)
      (.big [1, 2, 6] [0] 2 1))
    (.big [0, 1, 6] [2] 1 0))

/-- The part for the rows that begin with `[-1]` is correct. -/
theorem check_extTreeSixXPart2 :
    extTreeSixXPart2.check (repRows .X₆) (ExceptionalType.rank .X₆)
      [.X₇] [-1] = true := by
  decide +kernel

/-- A part of the certificate: the rows that begin with `[0]`. -/
def extTreeSixXPart3 : ExtTree :=
  (.branch
    (.big [0, 1, 6] [1, 2] 1 0)
    (.branch
      (.big [1, 2, 6] [1] 2 0)
      (.big [1, 2, 6] [1] 2 0)
      (.big [1, 2, 6] [1, 0, 1] 2 0)
      (.big [1, 2, 6] [2] 1 0)
      (.big [1, 2, 6] [2] 1 0))
    (.branch
      (.big [1, 2, 6] [1] 2 0)
      (.big [1, 2, 6] [1, 0] 2 1)
      (.branch
        (.big [0, 3, 6] [1, 2] 1 0)
        (.branch
          (.big [3, 4, 6] [1] 2 0)
          (.big [3, 4, 6] [1] 2 0)
          (.big [3, 4, 6] [1, 0, 1] 2 0)
          (.big [3, 4, 6] [2] 1 0)
          (.big [3, 4, 6] [2] 1 0))
        (.branch
          (.big [3, 4, 6] [1] 2 0)
          (.big [3, 4, 6] [1, 0] 2 1)
          (.branch
            (.big [0, 5, 6] [1, 2] 1 0)
            (.big [0, 1, 2, 4, 5, 6] [0, 1, 2, 4, 3] 5 4)
            .zero
            (.big [0, 1, 2, 4, 5, 6] [0, 1, 2, 3, 4, 3] 5 4)
            (.big [0, 5, 6] [0, 1, 2] 1 0))
          (.big [3, 4, 6] [0, 1, 0] 2 1)
          (.big [3, 4, 6] [0, 1] 2 0))
        (.branch
          (.big [3, 4, 6] [1] 2 0)
          (.branch
            (.big [0, 4, 5, 6] [0, 2] 3 1)
            (.big [0, 1, 2, 4, 5, 6] [0, 1, 2, 4] 5 3)
            (.big [0, 1, 2, 4, 5, 6] [0, 1, 2, 4, 3, 4] 5 3)
            (.big [0, 1, 2, 4, 5, 6] [0, 1, 2, 5] 4 3)
            (.big [0, 4, 5, 6] [0, 3] 2 1))
          (.big [3, 4, 6] [0, 1] 2 0)
          (.big [3, 4, 6] [0] 2 1)
          (.big [3, 4, 6] [0] 2 1))
        (.big [0, 3, 6] [0, 1, 2] 1 0))
      (.big [1, 2, 6] [0, 1, 0] 2 1)
      (.big [1, 2, 6] [0, 1] 2 0))
    (.branch
      (.big [1, 2, 6] [1] 2 0)
      (.branch
        (.big [0, 2, 3, 6] [0, 2] 3 1)
        (.branch
          (.big [3, 4, 6] [1] 2 0)
          (.big [3, 4, 6] [1] 2 0)
          (.big [3, 4, 6] [1, 0, 1] 2 0)
          (.big [3, 4, 6] [2] 1 0)
          (.big [3, 4, 6] [2] 1 0))
        (.branch
          (.big [3, 4, 6] [1] 2 0)
          (.big [3, 4, 6] [1, 0] 2 1)
          (.branch
            (.big [0, 2, 5, 6] [0, 2] 3 1)
            (.big [0, 2, 3, 4, 5, 6] [0, 2, 3, 4] 5 1)
            (.big [0, 2, 3, 4, 5, 6] [0, 2, 3, 4, 1, 4] 5 1)
            (.big [0, 2, 3, 4, 5, 6] [0, 2, 3, 5] 4 1)
            (.big [0, 2, 5, 6] [0, 3] 2 1))
          (.big [3, 4, 6] [0, 1, 0] 2 1)
          (.big [0, 1, 4, 6] [0, 2] 3 1))
        (.branch
          (.big [3, 4, 6] [1] 2 0)
          (.branch
            (.big [0, 4, 5, 6] [0, 2] 3 1)
            (.big [0, 1, 4, 5, 6] [0, 3, 4] 2 1)
            (.big [0, 1, 4, 5, 6] [0, 3, 4, 1, 2] 1 0)
            (.big [0, 1, 2, 4, 5, 6] [0, 1, 2, 5] 4 3)
            (.big [0, 4, 5, 6] [0, 3] 2 1))
          (.big [3, 4, 6] [0, 1] 2 0)
          (.big [3, 4, 6] [0] 2 1)
          (.big [3, 4, 6] [0] 2 1))
        (.big [0, 2, 3, 6] [0, 3] 2 1))
      (.big [1, 2, 6] [0, 1] 2 0)
      (.big [1, 2, 6] [0] 2 1)
      (.big [1, 2, 6] [0] 2 1))
    (.big [0, 1, 6] [0, 1, 2] 1 0))

/-- The part for the rows that begin with `[0]` is correct. -/
theorem check_extTreeSixXPart3 :
    extTreeSixXPart3.check (repRows .X₆) (ExceptionalType.rank .X₆)
      [.X₇] [0] = true := by
  decide +kernel

/-- A part of the certificate: the rows that begin with `[1]`. -/
def extTreeSixXPart4 : ExtTree :=
  (.branch
    (.branch
      (.big [1, 2, 6] [1] 2 0)
      (.big [1, 2, 6] [1] 2 0)
      (.big [1, 2, 6] [1, 0] 2 1)
      (.big [1, 2, 6] [2] 1 0)
      (.big [0, 2, 6] [1] 2 0))
    (.branch
      (.big [1, 2, 6] [1] 2 0)
      (.big [1, 2, 6] [1] 2 0)
      (.big [1, 2, 6] [1, 0, 1] 2 0)
      (.big [1, 2, 6] [2] 1 0)
      (.big [0, 2, 6] [1] 2 0))
    (.branch
      (.big [1, 2, 6] [1] 2 0)
      (.big [1, 2, 6] [1, 0] 2 1)
      (.branch
        (.branch
          (.big [3, 4, 6] [1] 2 0)
          (.big [3, 4, 6] [1] 2 0)
          (.big [3, 4, 6] [1, 0] 2 1)
          (.big [3, 4, 6] [2] 1 0)
          (.big [0, 4, 6] [1] 2 0))
        (.branch
          (.big [3, 4, 6] [1] 2 0)
          (.big [3, 4, 6] [1] 2 0)
          (.big [3, 4, 6] [1, 0, 1] 2 0)
          (.big [3, 4, 6] [2] 1 0)
          (.big [0, 4, 6] [1] 2 0))
        (.branch
          (.big [3, 4, 6] [1] 2 0)
          (.big [3, 4, 6] [1, 0] 2 1)
          (.branch
            (.next .X₇ [] [0, 1, 2, 3, 4, 5, 6])
            (.big [0, 1, 2, 3, 5, 6] [0, 1, 2, 3, 4, 5] 3 2)
            (.big [0, 1, 2, 3, 5, 6] [0, 1, 2, 3, 4] 5 2)
            (.big [0, 1, 2, 5, 6] [0, 1, 2] 4 3)
            (.big [0, 5, 6] [0] 2 1))
          (.big [0, 1, 3, 4, 6] [0, 2, 3] 4 1)
          (.big [0, 4, 6] [1] 2 0))
        (.big [0, 1, 2, 3, 6] [0, 1, 2] 4 3)
        (.big [0, 3, 6] [0] 2 1))
      (.big [0, 1, 2, 6] [1, 2, 0] 3 1)
      (.big [0, 2, 6] [1] 2 0))
    (.branch
      (.big [1, 2, 6] [1] 2 0)
      (.branch
        (.big [0, 1, 3, 6] [3, 0] 2 1)
        (.branch
          (.big [3, 4, 6] [1] 2 0)
          (.big [3, 4, 6] [1] 2 0)
          (.big [0, 1, 3, 4, 6] [3, 0, 4] 2 1)
          (.big [3, 4, 6] [2] 1 0)
          (.big [0, 4, 6] [1] 2 0))
        (.big [0, 2, 3, 6] [3, 0, 1] 2 0)
        (.big [0, 2, 3, 6] [0, 3] 2 1)
        (.big [0, 3, 6] [0] 2 1))
      (.big [0, 1, 2, 6] [1, 0] 3 2)
      (.big [1, 2, 6] [0] 2 1)
      (.big [1, 2, 6] [0] 2 1))
    (.big [0, 1, 6] [0] 2 1))

/-- The part for the rows that begin with `[1]` is correct. -/
theorem check_extTreeSixXPart4 :
    extTreeSixXPart4.check (repRows .X₆) (ExceptionalType.rank .X₆)
      [.X₇] [1] = true := by
  decide +kernel

/-- A part of the certificate: the rows that begin with `[2]`. -/
def extTreeSixXPart5 : ExtTree :=
  (.branch
    (.big [0, 1, 6] [2] 1 0)
    (.branch
      (.big [1, 2, 6] [1] 2 0)
      (.big [1, 2, 6] [1] 2 0)
      (.big [0, 1, 2, 6] [2, 3] 1 0)
      (.big [0, 2, 6] [1] 2 0)
      (.big [0, 2, 6] [1] 2 0))
    (.big [0, 1, 6] [0, 2] 1 0)
    (.big [0, 1, 6] [0] 2 1)
    (.big [0, 1, 6] [0] 2 1))

/-- The part for the rows that begin with `[2]` is correct. -/
theorem check_extTreeSixXPart5 :
    extTreeSixXPart5.check (repRows .X₆) (ExceptionalType.rank .X₆)
      [.X₇] [2] = true := by
  decide +kernel

/-- The certificate for the one-vertex extensions of the representative of type `X₆`. -/
def extTreeSixX : ExtTree :=
  .branch extTreeSixXPart1 extTreeSixXPart2 extTreeSixXPart3 extTreeSixXPart4 extTreeSixXPart5

/-- The certificate for the one-vertex extensions of type `X₆` is correct. -/
theorem check_extTreeSixX :
    extTreeSixX.check (repRows .X₆) (ExceptionalType.rank .X₆)
      [.X₇] [] = true :=
  ExtTree.check_branch (by decide)
    check_extTreeSixXPart1
    check_extTreeSixXPart2
    check_extTreeSixXPart3
    check_extTreeSixXPart4
    check_extTreeSixXPart5

end Cluster.Quiv
